"""Route the memory-intensive Markov covariance batches before a GPU launch."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from core.config_catalog import ConfigCatalog
from core.gpu_pool_manager import grid_vram_gib
from core.server_orchestrator import _build_locked_runner_wrapper_script


class GridCapacityTests(unittest.TestCase):
    def test_markov_four_blocks(self):
        catalog = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")
        heavy = [n for n in range(199, 265) if grid_vram_gib(catalog.get(str(n))) == 20]
        self.assertEqual(heavy, [219, 224, 229, 235, 236, 237, 239])
        self.assertEqual(grid_vram_gib(catalog.get('V0210')), 12)

    def test_remote_checks_free_memory_while_locked(self):
        for gib, mib in ((20, 20480), (0, 12288)):
            wrapper = _build_locked_runner_wrapper_script(
                "gpu.lock", "work", "python", [], 1, gpu_index=0, min_vram_gib=gib)
            compile(wrapper, "GPU lease", "exec")
            guard = wrapper.index(f"< {mib}: raise RuntimeError('Low VRAM")
            self.assertLess(wrapper.index("fcntl.flock("), guard)
            self.assertLess(guard, wrapper.index("subprocess.Popen("))

    def test_memory_limit_applies_to_default_worker_count(self):
        from unittest.mock import patch
        from core import concurrency_guard as guard
        with patch.object(guard.os, "cpu_count", return_value=28), \
                patch.object(guard.os, "sysconf", side_effect=lambda k: {
                    "SC_PAGE_SIZE": 4096, "SC_PHYS_PAGES": 96 * 1024**3 // 4096}[k]), \
                patch.object(guard.Path, "exists", return_value=False), \
                patch.dict(guard.os.environ, DMFT_PREFLIGHT_SLOTS="6", clear=True), \
                patch.object(guard.sys, "platform", "darwin"):
            self.assertEqual(guard._validation_capacity(), 4)
            self.assertEqual(guard.validation_threads(True), 4)
            self.assertEqual(guard.validation_threads(False), 1)
            with patch.object(guard.sys, "platform", "linux"):
                self.assertEqual(guard.validation_threads(True), 1)
                with patch.dict(guard.os.environ, DMFT_MARKOV_THREADS="12"):
                    self.assertEqual(guard.validation_threads(True), 4)
                    self.assertEqual(guard.validation_threads(False), 1)
                    with patch.object(guard.os, "cpu_count", return_value=8):
                        self.assertEqual(guard.validation_threads(True), 2)
            with patch.object(guard.Path, "exists", return_value=True), \
                    patch.object(guard.Path, "read_text", return_value=str(36 * 1024**3)):
                self.assertEqual(guard._validation_capacity(), 1)
