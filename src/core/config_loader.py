"""
Portable Repository Path, Environment Variable, and Local Config Overlay Loader.

Allows `configs/workflow_config.yaml` in the public repository to remain 100% free of
machine-specific paths, private server hostnames, and API keys while seamlessly
overlaying an optional gitignored `configs/workflow_config.local.yaml` and environment
variables (`DMFT_LLM_API_KEY`, `DEEPSEEK_API_KEY`, `OPENAI_API_KEY`, `DMFT_SSH_HOST`,
`DMFT_SSH_PORT`, `DMFT_SSH_USER`, `DMFT_SSH_PASSWORD`) at runtime.
"""
from __future__ import annotations

import os
import re
import shutil
import sys
from pathlib import Path
from typing import Any, Dict, Iterable

import yaml

SRC_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = SRC_ROOT.parent

_ENV_PATTERN = re.compile(r"\$\{([A-Za-z_][A-Za-z0-9_]*)(?::-([^}]*))?\}")
_CREDENTIAL_ENV = {
    "<AGENTS APIKEY>": "DMFT_LLM_API_KEY",
    "<SERVERNAME>": "DMFT_SSH_HOST",
    "<SERVERPASSWORD>": "DMFT_SSH_PASSWORD",
}


def deep_merge_dicts(base: Dict[str, Any], override: Dict[str, Any]) -> Dict[str, Any]:
    merged: Dict[str, Any] = dict(base)
    for k, v in override.items():
        if isinstance(v, dict) and isinstance(merged.get(k), dict):
            merged[k] = deep_merge_dicts(merged[k], v)
        else:
            merged[k] = v
    return merged


def _expand_env_tokens(val: Any) -> Any:
    if isinstance(val, str):
        def _repl(m: re.Match[str]) -> str:
            var_name = m.group(1)
            default_val = m.group(2) if m.group(2) is not None else ""
            return os.environ.get(var_name, default_val)
        expanded = _ENV_PATTERN.sub(_repl, val)
        if expanded in _CREDENTIAL_ENV:
            configured = os.environ.get(_CREDENTIAL_ENV[expanded], "")
            return "" if configured == expanded else configured
        return expanded
    if isinstance(val, dict):
        return {k: _expand_env_tokens(v) for k, v in val.items()}
    if isinstance(val, list):
        return [_expand_env_tokens(x) for x in val]
    return val


def resolve_repo_path(raw_path: str | Path, base_root: Path = REPO_ROOT) -> Path:
    p = Path(os.path.expanduser(str(raw_path).strip()))
    if p.is_absolute():
        return p.resolve()
    return (base_root / p).resolve()


def _discover_binary(configured: str, binary_name: str, extra_candidates: Iterable[Path] = ()) -> str:
    cfg = str(configured or "").strip()
    if cfg and cfg.lower() != "auto":
        expanded = Path(os.path.expanduser(cfg))
        if expanded.exists():
            return str(expanded)
        found_cfg = shutil.which(cfg)
        if found_cfg:
            return found_cfg

    if binary_name == "python3" and Path(sys.executable).exists():
        return sys.executable

    found_path = shutil.which(binary_name)
    if found_path:
        return found_path

    for cand in extra_candidates:
        if cand.exists():
            return str(cand)

    return binary_name


def load_workflow_config(config_path: Path | None = None) -> Dict[str, Any]:
    """
    Loads `configs/workflow_config.yaml`, overlays `configs/workflow_config.local.yaml`
    when present alongside it, expands `${VAR:-default}` placeholders, resolves relative
    repository paths, and auto-discovers local toolchain binaries.
    """
    target_path = Path(config_path).resolve() if config_path is not None else (REPO_ROOT / "configs" / "workflow_config.yaml")
    raw_cfg: Dict[str, Any] = yaml.safe_load(target_path.read_text(encoding="utf-8")) or {}

    if target_path.name == "workflow_config.yaml":
        local_override = target_path.with_name("workflow_config.local.yaml")
        if local_override.exists():
            local_cfg = yaml.safe_load(local_override.read_text(encoding="utf-8")) or {}
            if isinstance(local_cfg, dict):
                raw_cfg = deep_merge_dicts(raw_cfg, local_cfg)

    cfg: Dict[str, Any] = _expand_env_tokens(raw_cfg)

    proj = cfg.setdefault("project", {})
    ws_root = resolve_repo_path(proj.get("workspace_root") or ".", REPO_ROOT)
    proj["workspace_root"] = str(ws_root)
    proj["data_root"] = str(resolve_repo_path(proj.get("data_root") or "data", ws_root))
    proj["classification_tsv"] = str(
        resolve_repo_path(
            proj.get("classification_tsv") or "data/linear_v_1584_configurations.tsv",
            ws_root,
        )
    )
    proj["cluster_state_dir"] = str(
        resolve_repo_path(proj.get("cluster_state_dir") or ".cluster_state", ws_root)
    )

    llm = cfg.setdefault("llm_api", {})
    if not llm.get("api_key"):
        for env_key in ("DMFT_LLM_API_KEY", "DEEPSEEK_API_KEY"):
            key = os.environ.get(env_key)
            if key and key != "<AGENTS APIKEY>":
                llm["api_key"] = key
                break

    supervisor = cfg.setdefault("supervisor", {})
    supervisor["api_key"] = os.getenv("OPENAI_API_KEY") or supervisor.get("api_key", "")
    supervisor["review_mode"] = "independent_slices"
    supervisor["worker"] = {k: llm.get(k) for k in ("api_key", "base_url", "timeout_seconds", "max_tokens")}
    home = Path.home()
    tc = cfg.setdefault("toolchains", {})
    tc["python_bin"] = _discover_binary(tc.get("python_bin", "auto"), "python3")
    texlive_cands = sorted(home.glob("local/texlive/*/bin/*/pdflatex"), reverse=True) + sorted(
        Path("/usr/local/texlive").glob("*/bin/*/pdflatex"), reverse=True
    )
    tc["pdflatex_bin"] = _discover_binary(
        tc.get("pdflatex_bin", "auto"),
        "pdflatex",
        [Path("/Library/TeX/texbin/pdflatex"), *texlive_cands, Path("/usr/bin/pdflatex")],
    )
    coq_app_bins = (
        sorted(home.glob("Applications/Coq-Platform*/Contents/Resources/bin"), reverse=True)
        + sorted(Path("/Applications").glob("Coq-Platform*/Contents/Resources/bin"), reverse=True)
    )
    tc["coqc_bin"] = _discover_binary(
        tc.get("coqc_bin", "auto"),
        "coqc",
        [b / "coqc" for b in coq_app_bins],
    )
    tc["coqchk_bin"] = _discover_binary(
        tc.get("coqchk_bin", "auto"),
        "coqchk",
        [b / "coqchk" for b in coq_app_bins],
    )
    elan_tc_bins = sorted(home.glob(".elan/toolchains/leanprover--lean4---v*/bin"), reverse=True)
    tc["lean_bin"] = _discover_binary(
        tc.get("lean_bin", "auto"),
        "lean",
        [home / ".elan" / "bin" / "lean", *[b / "lean" for b in elan_tc_bins]],
    )
    tc["lake_bin"] = _discover_binary(
        tc.get("lake_bin", "auto"),
        "lake",
        [home / ".elan" / "bin" / "lake", *[b / "lake" for b in elan_tc_bins]],
    )
    tc["coq_foundations_dir"] = str(
        resolve_repo_path(
            tc.get("coq_foundations_dir") or "formal_foundations/coq_foundations",
            ws_root,
        )
    )
    tc["lean_workspace_dir"] = str(
        resolve_repo_path(
            tc.get("lean_workspace_dir") or "formal_foundations/lean_workspace",
            ws_root,
        )
    )

    srv = cfg.setdefault("remote_gpu_server", {})
    if isinstance(srv.get("port"), str) and srv["port"].strip().isdigit():
        srv["port"] = int(srv["port"].strip())
    elif not srv.get("port"):
        srv["port"] = 22

    return cfg
