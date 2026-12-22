#!/usr/bin/env bash
# =============================================================================
# Build Formal Verification Foundations (Coq 8.20 & Lean 4.15 + Mathlib)
# =============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

COQC_BIN="${COQC_BIN:-$(command -v coqc || true)}"
if [[ -z "${COQC_BIN}" ]]; then
  for cand in \
    "${HOME}/Applications"/Coq-Platform*/Contents/Resources/bin/coqc \
    "/Applications"/Coq-Platform*/Contents/Resources/bin/coqc \
    "${HOME}/.gemini/users"/*/coq_env/bin/coqc; do
    if [[ -x "${cand}" ]]; then
      COQC_BIN="${cand}"
      break
    fi
  done
fi
COQCHK_BIN="${COQCHK_BIN:-$(command -v coqchk || true)}"
if [[ -z "${COQCHK_BIN}" && -n "${COQC_BIN}" && -x "$(dirname "${COQC_BIN}")/coqchk" ]]; then
  COQCHK_BIN="$(dirname "${COQC_BIN}")/coqchk"
fi

LAKE_BIN="${LAKE_BIN:-$(command -v lake || true)}"
if [[ -z "${LAKE_BIN}" && -x "${HOME}/.elan/bin/lake" ]]; then
  LAKE_BIN="${HOME}/.elan/bin/lake"
fi
if [[ -z "${LAKE_BIN}" ]]; then
  for cand in "${HOME}/.elan/toolchains"/leanprover--lean4---v*/bin/lake; do
    if [[ -x "${cand}" ]]; then
      LAKE_BIN="${cand}"
      break
    fi
  done
fi

echo "=== [1/2] Building Coq 8.20 Foundations ==="
if [[ -z "${COQC_BIN}" ]]; then
  echo "[WARN] coqc not found on PATH; set COQC_BIN=/path/to/coqc to compile Coq foundations."
else
  "${COQC_BIN}" --version | head -n 1
  V0001_DIR="${REPO_ROOT}/formal_foundations/coq_foundations/V0001DMFT"
  V0032_DIR="${REPO_ROOT}/formal_foundations/coq_foundations/V0032Base"

  for vf in \
    Step01_03_MicroFGF_Dirac_Fourier.v \
    Step04_06_GaussFeature_OP_MacroAction.v \
    Step07_08_Saddle_Causality_HST.v \
    Step09_10_TiltedWick_ClosedEvolution.v \
    Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.v; do
    echo "  [coqc] V0001DMFT/${vf}"
    "${COQC_BIN}" -Q "${V0001_DIR}" V0001DMFT "${V0001_DIR}/${vf}"
  done

  for vf in \
    V0032_Step01_06_Micro_Fourier_MacroAction.v \
    V0032_Step07_10_Saddle_Wick_ClosedEvolution.v; do
    echo "  [coqc] V0032Base/${vf}"
    "${COQC_BIN}" -Q "${V0001_DIR}" V0001DMFT -Q "${V0032_DIR}" V0032DMFT "${V0032_DIR}/${vf}"
  done
  echo "  -> Coq 8.20 foundations compiled cleanly."
fi

echo "=== [2/2] Building Lean 4.15 Workspace (Mathlib + DMFTFoundations) ==="
if [[ -z "${LAKE_BIN}" ]]; then
  echo "[WARN] lake not found on PATH; install elan (leanprover/lean4:v4.15.0) to build Lean foundations."
else
  cd "${REPO_ROOT}/formal_foundations/lean_workspace"
  "${LAKE_BIN}" exe cache get || true
  "${LAKE_BIN}" build
  echo "  -> Lean 4.15 workspace built cleanly."
fi
