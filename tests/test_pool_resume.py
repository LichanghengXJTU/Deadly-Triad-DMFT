"""Pool restarts must preserve review history, input hashes and reported measurements."""
from __future__ import annotations

import hashlib
import io
import json
from contextlib import ExitStack, redirect_stdout
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

import dmft_pool_runner as pool
import remote_autonomous_ctl as controller
from core import independent_review as ir
from core.config_catalog import ConfigCatalog


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class PoolResumeTests(unittest.TestCase):
    cid = "V0203"
    stage4 = ["--from-stage", "4", "--reuse-certified-stage4-code"]
    grid = {"synthetic": True}

    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()
        self.staging = self.base / "runs"
        self.root = self.staging / self.cid
        self.audit = self.root / "00_audit"
        self.compute = self.root / "04_compute_and_curves"
        self.results = self.compute / "results"
        self.results.mkdir(parents=True)
        self.audit.mkdir()
        self.spec = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv").get(self.cid)
        self.preflight = self.audit / "code_preflight.json"
        self.attempt = self.audit / "supervisor_attempt_01.json"
        self.receipt = self.audit / "execution_approval.json"
        self.summary = self.results / f"{self.cid}_master_compute_summary.json"
        self.impl = ("micro_mc_impl.py", "macro_dmft_impl.py")
        for name in self.impl:
            (self.compute / name).write_text(name)
        self.check = dict(config_id=self.cid, sha256={name: sha(self.compute / name) for name in self.impl},
                          fp64={"micro": "SMOKE_MICRO_4ENV_OK", "macro": "SMOKE_MACRO_4ENV_OK"},
                          paired="PRE_SSH_CONSISTENCY")
        write(self.preflight, self.check)
        self.stack.enter_context(patch("core.supervisor._request", side_effect=AssertionError("No submission")))
        self.stack.enter_context(patch("core.independent_review.prepare", side_effect=AssertionError("No model")))

    def plan(self, **args):
        return pool._resume_args(self.root, self.spec, self.grid, resume_drafts=False, **args)

    def approve(self):
        write(self.attempt, {"review": {"findings": []}})
        runner = self.compute / "remote_grid_runner.py"
        runner.write_text("original approved runner")
        write(self.compute / "deadly_triad_grid.json", self.grid)
        self.files = (*self.impl, runner.name, "deadly_triad_grid.json")
        approval = dict(config_id=self.cid, digest="reviewed",
                        sha256={name: sha(self.compute / name) for name in self.files})
        write(self.receipt, approval)
        return approval

    def finish(self, error=3):
        approval = self.approve()
        agg = dict(env_feature_4x4_median_dyn_l2_err_pct=error,
                   env_feature_4x4_median_noise_full_matrix_err_pct=error,
                   c2_satisfied_median_dyn_l2_err_pct=error,
                   c2_satisfied_median_noise_full_matrix_err_pct=error,
                   c2_satisfied_p95_noise_full_matrix_err_pct=error,
                   global_valid_window_max_norm_order_ratio=error)
        rows = [dict(cell_id=f"cell_{i}", pre_Tmax_noise_frob_err_pct=error) for i in range(104)]
        hashes = dict(zip(("micro_code_sha256", "macro_code_sha256", "runner_sha256", "grid_sha256"),
                          approval["sha256"].values()))
        write(self.summary, dict(config_id=self.cid, review_digest=approval["digest"], aggregate_metrics=agg,
                                 total_grid_conditions=104, conditions=rows, **hashes))
        report = dict(config_id=self.cid, conditions=104, condition_records=rows)
        write(self.audit / "agent_isolation_manifest.json",
              dict(config_id=self.cid, all_gatekeepers_passed=True, zero_memory_sharing_enforced=True,
                   zero_locked_fallback_used=True))
        write(self.audit / "result_review.json", report)
        write(self.audit / "workflow_run_manifest.json",
              dict(config_id=self.cid, supervisor=approval, gpu_aggregate_metrics=agg, executed_server_id="test",
                   all_gatekeepers_passed=True, zero_locked_fallback_used=True, zero_memory_sharing_enforced=True,
                   review_status="pending_manual_review"))
        (self.results / f"{self.cid}_comparison.md").write_text("checked")
        self.offline = self.stack.enter_context(patch("core.supervisor.supervise", return_value=approval))
        self.stack.enter_context(patch("core.manual_review.evidence"))
        self.audit_results = self.stack.enter_context(patch("validators.result_audit.audit_results", return_value=report))
        self.stack.enter_context(patch("validators.result_audit.render_comparison_report", return_value="checked"))

    def run_pool(self, callback, *flags):
        """Use the real queue and retry dispatch with entirely local fakes."""
        write(self.base / "gpu.json", {"servers": []})
        write(self.base / "grid.json", self.grid)
        mgr = SimpleNamespace(cards=[1], ledger_path=self.base / "unused")
        cfg = dict(project=dict(workspace_root=str(self.base), cluster_state_dir=str(self.base),
                                classification_tsv=str(ROOT / "data/linear_v_1584_configurations.tsv")),
                   supervisor={}, toolchains={"python_bin": "mocked"})
        argv = ["pool", "--configs", f"{self.cid},{self.cid}", "--grid-config", str(self.base / "grid.json"),
                "--concurrent-configs", "1", *flags]
        self.stack.enter_context(patch.object(sys, "argv", argv))
        self.stack.enter_context(patch.object(pool, "load_workflow_config", return_value=cfg))
        self.stack.enter_context(patch.object(pool, "load_effective_pool_config",
                                       return_value={"manifest_path": self.base / "gpu.json"}))
        self.stack.enter_context(patch.object(pool, "provision_and_probe_gpu_pool", side_effect=AssertionError("No probe")))
        self.stack.enter_context(patch.object(pool, "DynamicGPUPoolManager", return_value=mgr))
        self.stack.enter_context(patch.object(pool, "print_hardware_manifest"))
        self.stack.enter_context(patch.object(pool.signal, "signal"))
        self.stack.enter_context(patch.object(pool.time, "sleep"))
        proc = self.stack.enter_context(patch.object(pool.subprocess, "Popen", side_effect=callback))
        with redirect_stdout(io.StringIO()):
            try:
                pool.main()
                rc = 0
            except SystemExit as exc:
                rc = exc.code
        return rc, proc, json.loads((self.base / "pool_status.json").read_text())

    def test_clean_restart_retains_linked_evidence_and_archives_only_the_draft(self):
        self.approve()
        records = ("supervisor_extension.json", "review_slice_a_x.json", "review_retry_a_x.json",
                   "review_revision_x.json", "review_decision_x.json", "model_usage.jsonl")
        for name in records:
            write(self.audit / name, {"keep": True})
        self.assertEqual(pool._archive_previous_drafts(self.staging, [self.cid]), 1)
        for name in (*records, self.attempt.name):
            self.assertTrue((self.audit / name).is_file(), name)
        self.assertFalse(self.receipt.exists())
        self.assertFalse(self.preflight.exists())
        self.assertEqual(self.plan(clean_restart=True), [])
        self.assertEqual(len(list(self.staging.glob("archive/*/*/00_audit/execution_approval.json"))), 1)

    def test_pending_or_held_inputs_cannot_be_archived(self):
        write(self.attempt, {"response_id": "resp_pending"})
        with self.assertRaisesRegex(ValueError, "pending"):
            pool._archive_previous_drafts(self.staging, [self.cid])
        self.assertTrue(self.preflight.is_file())
        (self.audit / "hold").touch()
        for action in (self.plan, lambda: pool._archive_previous_drafts(self.staging, [self.cid])):
            with self.assertRaisesRegex(ValueError, "correction"):
                action()

    def test_stage4_uses_both_preflight_hashes_even_without_resume_flag(self):
        self.assertEqual(self.plan(), self.stage4)
        for name in self.impl:
            (self.compute / name).write_text("modified")
            with self.assertRaisesRegex(ValueError, "preflight"):
                self.plan()
            (self.compute / name).write_text(name)
        for bad in ({"config_id": "V0204"}, {"paired": ""}, {"fp64": {"micro": "", "macro": ""}}):
            write(self.preflight, dict(self.check, **bad))
            with self.assertRaisesRegex(ValueError, "preflight"):
                self.plan()

    def test_pending_poll_requires_unchanged_packet(self):
        bundle = dict(spec={"config_id": self.cid}, units=["Step01"], files={"s": "source"})
        target = ir.digest(ir.joint_payload(ir.joint_packet(bundle, {})))
        write(self.attempt, dict(response_id="resp_pending", digest=target))
        with patch("core.supervisor.build_bundle", return_value=bundle), patch.object(ir, "read_slices", return_value={}):
            self.assertEqual(self.plan(), self.stage4)
            bundle["files"]["s"] = "changed"
            with self.assertRaisesRegex(ValueError, "different inputs"):
                self.plan()

    def test_ambiguous_post_or_lost_history_blocks_automatic_retries(self):
        for row in ({}, {"response_id": "resp_failed", "terminal": "failed"}):
            write(self.attempt, row)
            with self.assertRaisesRegex(ValueError, "Unresolved"):
                self.plan()
        self.attempt.unlink()
        (self.audit / "model_usage.jsonl").write_text('{"provider":"openai"}\n')
        with self.assertRaisesRegex(ValueError, "billed"):
            self.plan()

    def test_approved_pair_replays_exactly_even_with_old_reservation(self):
        self.approve()
        self.attempt.rename(self.audit / "supervisor_attempt_02.json")
        write(self.attempt, {"digest": "old reservation"})
        self.assertEqual(self.plan(), self.stage4)
        (self.compute / "remote_grid_runner.py").write_text("different runner")
        with self.assertRaisesRegex(ValueError, "differ"):
            self.plan()

    def test_stale_summary_is_quarantined_not_recomputed(self):
        self.finish()
        self.assertEqual(self.plan(), ["--from-stage", "5"])
        doc = json.loads(self.summary.read_text())
        for key in ("review_digest", "micro_code_sha256", "macro_code_sha256", "grid_sha256", "runner_sha256"):
            write(self.summary, dict(doc, **{key: "stale"}))
            with self.assertRaisesRegex(ValueError, "summary"):
                self.plan()
        self.summary.unlink()
        with self.assertRaisesRegex(ValueError, "Missing GPU summary"):
            self.plan()

    def test_new_network_attempt_resumes_approval_and_honors_retry_bound(self):
        self.preflight.unlink()

        def worker(cmd, **kwargs):
            write(self.preflight, self.check)
            self.approve()
            kwargs["stdout"].write("Network is unreachable\n")
            return SimpleNamespace(wait=lambda: 1)

        rc, proc, status = self.run_pool(worker, "--transient-retries", "1")
        self.assertEqual(rc, 1)
        self.assertEqual(status["total_target_configs"], 1)
        self.assertEqual(proc.call_count, 2)
        self.assertNotIn("--from-stage", proc.call_args_list[0].args[0])
        self.assertEqual(proc.call_args_list[1].args[0][-3:], self.stage4)
        self.assertNotEqual(status["overall_state"], "COMPLETED_ALL_CERTIFIED")

    def test_explicit_objection_is_not_retried(self):
        def worker(cmd, **kwargs):
            kwargs["stdout"].write("Connection timed out\nValueError: Independent issues require individual decisions\n")
            return SimpleNamespace(wait=lambda: 1)

        rc, proc, _ = self.run_pool(worker, "--transient-retries", "4")
        self.assertEqual(rc, 1)
        self.assertEqual(proc.call_count, 1)

    def test_large_finite_errors_never_trigger_a_rerun_or_extra_review(self):
        self.finish(error=1.e8)
        self.assertEqual(self.plan(), ["--from-stage", "5"])
        rc, proc, status = self.run_pool(AssertionError("No relaunch"), "--skip-completed",
                                         "--max-error-tolerance-pct", "0", "--circuit-breaker-max-hard-failures", "1")
        self.assertEqual(rc, 0)
        proc.assert_not_called()
        self.assertFalse(status["failed_configs"])
        self.assertEqual(status["overall_state"], "PENDING_MANUAL_REVIEW")
        self.assertFalse(status["circuit_breaker_tripped"])
        result = status["completed_configs"][self.cid]
        self.assertEqual(result["c2_noise_err_pct"], 1.e8)
        self.assertNotIn("accuracy_alert", result)
        self.assertTrue(self.offline.call_args.kwargs["resume_only"])
        self.audit_results.assert_called_once()

    def test_fresh_high_error_output_completes_once_without_threshold(self):
        def worker(cmd, **kwargs):
            self.finish(error=1.e8)
            return SimpleNamespace(wait=lambda: 0)

        rc, proc, status = self.run_pool(worker, "--max-error-tolerance-pct", "0", "--transient-retries", "3")
        self.assertEqual(rc, 0)
        self.assertEqual(proc.call_count, 1)
        self.assertNotIn("--max-error-tolerance-pct", proc.call_args.args[0])
        self.assertEqual(status["completed_configs"][self.cid]["c2_noise_err_pct"], 1.e8)
        self.assertFalse(status["failed_configs"])

    def test_nonfinite_measurement_still_fails_without_relaunch(self):
        self.finish(error=1.e8)
        data = json.loads(self.summary.read_text())
        data["conditions"][-1]["pre_Tmax_noise_frob_err_pct"] = float("inf")
        write(self.summary, data)
        rc, proc, status = self.run_pool(AssertionError("No relaunch"), "--skip-completed")
        self.assertEqual(rc, 1)
        proc.assert_not_called()
        self.assertTrue(status["failed_configs"][self.cid]["hard_physics_or_audit_violation"])
        self.assertIn("invalid metric", status["failed_configs"][self.cid]["error"])

    def test_missing_condition_rejects_an_otherwise_successful_worker(self):
        def worker(cmd, **kwargs):
            self.finish(error=1.e8)
            path = self.audit / "result_review.json"
            report = json.loads(path.read_text())
            report["condition_records"].pop()
            write(path, report)
            return SimpleNamespace(wait=lambda: 0)

        rc, proc, status = self.run_pool(worker, "--transient-retries", "3")
        self.assertEqual(rc, 1)
        self.assertEqual(proc.call_count, 1)
        self.assertIn("manifest", status["failed_configs"][self.cid]["error"])

    def test_skip_means_offline_replay_without_signing(self):
        self.finish()
        rc, proc, status = self.run_pool(AssertionError("No relaunch"), "--skip-completed")
        self.assertEqual(rc, 0)
        proc.assert_not_called()
        self.assertTrue(self.offline.call_args.kwargs["resume_only"])
        self.assertEqual(status["overall_state"], "PENDING_MANUAL_REVIEW")
        self.assertEqual(status["completed_configs"][self.cid]["status"], "PENDING_MANUAL_REVIEW")

    def test_large_errors_do_not_mask_a_real_isolation_failure(self):
        self.finish(error=1.e8)
        isolation = self.audit / "agent_isolation_manifest.json"
        write(isolation, dict(json.loads(isolation.read_text()), all_gatekeepers_passed=False))
        rc, proc, status = self.run_pool(AssertionError("No relaunch"), "--skip-completed", "--circuit-breaker-max-hard-failures", "1")
        self.assertEqual(rc, 1)
        proc.assert_not_called()
        self.assertTrue(status["circuit_breaker_tripped"])
        self.assertTrue(status["failed_configs"][self.cid]["hard_physics_or_audit_violation"])
        self.assertIn("isolation", status["failed_configs"][self.cid]["error"])

    def test_offline_failure_does_not_fall_back_to_generation(self):
        self.finish()
        self.offline.side_effect = ValueError("Missing review history or retained objection")
        rc, proc, status = self.run_pool(AssertionError("No relaunch"), "--skip-completed")
        self.assertEqual(rc, 1)
        proc.assert_not_called()
        self.assertIn("Missing review history", status["failed_configs"][self.cid]["error"])

    def test_signed_review_is_checked_and_distinct_from_legacy_status(self):
        self.finish(error=1.e8)
        write(self.audit / "manual_review.json", {"synthetic": True})
        with patch("core.manual_review.verify") as verify:
            rc, proc, status = self.run_pool(AssertionError("No relaunch"))
            verify.assert_called_once_with(self.root)
        self.assertEqual(rc, 0)
        proc.assert_not_called()
        self.assertEqual(status["overall_state"], "COMPLETED_ALL_CERTIFIED")
        self.assertTrue(status["completed_configs"][self.cid]["manual_review_verified"])

    def test_unsigned_manifest_cannot_hide_new_rejection_or_queued_rerun(self):
        target = {f"V{i:04d}" for i in range(199, 207)}
        local = {cid: {"review_status": "pending_manual_review"} for cid in target}
        snap = {"pool_status": {
            "active_configs": {"V0199": {}}, "queued_configs": ["V0200"],
            "failed_configs": {"V0201": {"status": "FAILED"}, "V0202": {"status": "ACCURACY_REVIEW_REQUIRED"}},
            "completed_configs": {"V0203": {"status": "PENDING_MANUAL_REVIEW"},
                                  "V0204": {"status": "CERTIFIED", "manual_review_verified": True}}},
            "disk_certified": [{"cid": "V0205", "review_recorded": True},
                               {"cid": "V0206", "accuracy_alert": True, "review_status": "pending_manual_review"}]}
        groups, active, failed = controller._status_groups(target, local, snap)
        self.assertEqual(set(active), {"V0199"})
        self.assertEqual(set(failed), {"V0201"})
        self.assertEqual(groups["Manual review verified by pool"], ["V0204"])
        self.assertEqual(groups["Pending manual review"], ["V0202", "V0203", "V0206"])
        self.assertEqual(groups["Review file present, verification unconfirmed"], ["V0205"])
        self.assertNotIn("V0200", sum(groups.values(), []))

    def test_historical_cache_shows_completion_without_claiming_manual_review(self):
        snap = {"pool_status": {"completed_configs": {"V0203": {"status": "CERTIFIED"}}},
                "disk_certified": [{"cid": "V0204"}]}
        groups, _, _ = controller._status_groups({"V0203", "V0204"}, {}, snap)
        self.assertEqual(groups["Legacy completion, review status unknown"], ["V0203", "V0204"])
        self.assertFalse(groups["Manual review verified by pool"])
        snap["pool_status"]["is_overhaul_active"] = True
        groups, _, _ = controller._status_groups({"V0203", "V0204"}, {}, snap)
        self.assertEqual(groups["Legacy completion, review status unknown"], ["V0203"])

    def test_legacy_measurement_status_is_neither_failure_nor_certification(self):
        snap = {"pool_status": {"failed_configs": {self.cid: {"status": "ACCURACY_REVIEW_REQUIRED"}}}}
        groups, _, failed = controller._status_groups({self.cid}, {}, snap)
        self.assertFalse(failed)
        self.assertEqual(groups["Legacy completion, review status unknown"], [self.cid])
        self.assertFalse(groups["Manual review verified by pool"])

    def test_autonomous_launch_omits_retired_threshold(self):
        args = SimpleNamespace(remote_repo="/synthetic", start=self.cid, end=self.cid,
                               concurrent_configs=1, agents_per_config=1)
        with patch.object(controller, "_get_primary_server_cfg", return_value={}), \
                patch.object(controller, "_run_ssh_bash_script", return_value=(0, "", "")) as fake, \
                redirect_stdout(io.StringIO()):
            self.assertEqual(controller.cmd_ensure_running(args), 0)
        self.assertNotIn("--max-error-tolerance-pct", fake.call_args.kwargs["bash_script"])

    def test_remote_probe_is_valid_python_without_connecting(self):
        with patch.object(controller, "_run_ssh_bash_script", return_value=(0, "REMOTE_SNAP_JSON:{}", "")) as fake:
            online, _, _ = controller._query_remote_snapshot({}, "/synthetic")
        self.assertTrue(online)
        probe = fake.call_args.kwargs["bash_script"].split("<<'PY'\n")[1].rsplit("\nPY", 1)[0]
        compile(probe, "synthetic_probe", "exec")


if __name__ == "__main__":
    unittest.main()
