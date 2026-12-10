r"""
Stage 3A — 10 or 11 Independent Lean 4 Formal Verification Agents (`LeanStep01`..`LeanStep10/11`):
Every DMFT step has its own dedicated Lean 4.15.0 formal verification agent (completely isolated
from Agent 00, MathStep agents, CoqStep agents, and other LeanStep agents).

Receives Stage 2's certified mathematical conclusion, Wolfram `.wls` identities, and the
read-only `DMFTFoundations` API signature header (NO pre-written proof module!), proving
every step's algebraic/analytic equalities (`LHS = RHS`) with `0 sorry`, `0 custom axiom`,
and `0 vacuous conjuncts`, followed by end-to-end `MasterChain` build + `#print axioms`.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
from typing import Any, Dict, List, Optional, Tuple

from core.config_catalog import RLConfigSpec
from core.stateless_agent import StatelessAgentEngine
from schemas.step_contracts import StepContract
from validators.lean_validator import LeanFormalValidator


SYSTEM_PROMPT_LEAN_STEP = r"""You are an independent Step-Specific Lean 4 Formal Verification Agent (Lean 4.15.0 + Mathlib) in a tightly constrained DMFT workflow.
You have ZERO shared memory with any other agent and receive NO pre-written Lean proof body.
Your task is to formally state and prove the assigned DMFT derivation step theorem in Lean 4 over `DMFTFoundations`, outputting strict JSON:
{
  "step_code": "StepXX",
  "theorem_name": "<exact required_theorem_name>",
  "lean_code": "<complete self-contained Lean 4 module starting with `import DMFTFoundations`>"
}

HARD GATEKEEPER CONSTRAINTS (ANY VIOLATION TRIGGERS IMMEDIATE REJECTION):
1. ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `extern`, ZERO `implemented_by` anywhere in the source (including comments!).
2. ANTI-VACUITY GATEKEEPER (APPLIES TO ALL TOP-LEVEL `theorem` DECLARATIONS, INCLUDING `private theorem` HELPERS!):
   - Never prove `: True`, `: 0 = 0`, `: 10 = 10`, or reflexive `: A = A` conjuncts!
   - Every `theorem` declared in the file MUST take at least one typed mathematical parameter `(x : ...)` and prove an explicit `= / ≤ / < / ↔` proposition with zero reflexive `A = A` conjuncts (prefer `have h : ... := by ...` inside your main proof rather than parameterless helper `theorem`s).
   - Your `theorem <required_theorem_name>` MUST quantify over typed mathematical parameters (`(N M B : ℕ)`, `(sig_pi sig_mu tau xi : ℝ)`, `(P A Q1 : Mat)`, etc.) and prove the genuine `LHS = RHS` (or inequality) identities specified in `formal_proof_goal_spec` corresponding to `certified_step_conclusion_latex`.
3. MODULE STRUCTURE & CROSS-MODULE NAMESPACE HYGIENE:
   - Start with `import DMFTFoundations`
   - `noncomputable section`
   - `namespace <required_namespace>`
   - `open DMFTFoundations`
   - CRITICAL: Because `MasterChain` imports `ActiveProof.Step01`..`Step11` into the same `<required_namespace>`, EVERY optional local helper declaration (`def`, `abbrev`, `structure`, `inductive`, `lemma`, `theorem`) other than `theorem <required_theorem_name>` MUST be declared `private` (e.g., `private def matMul2 ...`, `private structure Sector4 ...`) OR prefixed with `<step_code>_` (e.g., `def step05_matMul2 ...`) so cross-step imports NEVER collide!
   - `theorem <required_theorem_name> ... := by ...` (MUST be public — NOT `private`!)
   - `end <required_namespace>`
4. API DISCIPLINE: Use ONLY types, definitions, and theorem signatures listed in `dmft_foundations_api_header` plus standard Lean 4.15 + Mathlib tactics (`exact`, `constructor`, `refine`, `rw`, `calc`, `ring`, `linarith`, `nlinarith`, `field_simp`, `norm_num`, `dsimp only`, `unfold`, `apply sumN_ext`, `intro`). Do NOT invent unverified `DMFTFoundations` identifier names!
"""


def _check_lean_cross_module_hygiene(lean_code: str, step_code: str, required_theorem: str) -> Optional[str]:
    """Rejects non-private, unprefixed top-level helpers that could collide across Step01..Step11 in MasterChain."""
    step_prefix = step_code.lower()
    decl_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?P<priv>private\s+|protected\s+)?(?:noncomputable\s+)?"
        r"(?P<kind>def|abbrev|structure|inductive|class|lemma|theorem)\s+(?P<name>[A-Za-z_][A-Za-z0-9_']*)"
    )
    in_block_comment = 0
    for raw_line in lean_code.splitlines():
        line = raw_line
        if "/-" in line or "-/" in line:
            i = 0
            cleaned = []
            while i < len(line):
                if line[i : i + 2] == "/-":
                    in_block_comment += 1
                    i += 2
                elif line[i : i + 2] == "-/" and in_block_comment > 0:
                    in_block_comment -= 1
                    i += 2
                else:
                    if in_block_comment == 0:
                        cleaned.append(line[i])
                    i += 1
            line = "".join(cleaned)
        elif in_block_comment > 0:
            continue
        line = line.split("--", 1)[0]
        m = decl_pat.match(line)
        if not m:
            continue
        priv = (m.group("priv") or "").strip()
        kind = m.group("kind")
        name = m.group("name")
        if name == required_theorem:
            if priv.startswith("private"):
                return f"Required theorem `{required_theorem}` MUST be public (do NOT mark `{required_theorem}` as `private`)!"
            continue
        if not priv.startswith("private") and not name.lower().startswith(step_prefix):
            return (
                f"Cross-module namespace collision risk in `{step_code}`: top-level `{kind} {name}` is public and not "
                f"prefixed with `{step_prefix}_`! Mark every local helper as `private {kind} {name}` (or rename to "
                f"`{step_prefix}_{name}`) so `MasterChain` importing Step01..Step11 never collides."
            )
    return None


def build_lean_master_chain_source(spec: RLConfigSpec, step_records: List[Dict[str, Any]]) -> str:
    cid = spec.config_id
    ns = f"{cid}Cert"
    imports = "\n".join([f"import ActiveProof.{r['step_code']}" for r in step_records])
    checks = "\n".join([f"#check @{ns}.{r['theorem_name']}" for r in step_records])
    return (
        "import DMFTFoundations\n"
        f"{imports}\n\n"
        "noncomputable section\n"
        f"namespace {ns}\n"
        "open DMFTFoundations\n\n"
        f"{checks}\n\n"
        f"theorem {cid.lower()}_complete_dmft_derivation_certified\n"
        "    {Omega : Type*} (E : NormExpectation Omega)\n"
        "    (L N M D B S_cnt : ℕ) (X_traj : Omega → ℕ → Param3)\n"
        "    (P A Q1 : Mat) (bbar p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)\n"
        "    (c_start : Vec) (h_step : ℕ → Vec) (i k : ℕ)\n"
        "    (hB : 0 < B) (hi : i < D) (hk : k < D)\n"
        "    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)\n"
        "    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :\n"
        "    let B_r   := (B : ℝ)\n"
        "    let R_mat := mat_mul D P (mat_trans A)\n"
        "    let APA   := mat_mul D (mat_mul D A P) (mat_trans A)\n"
        "    let bbT   := mat_outer bbar bbar\n"
        "    let I_p_A := mat_add mat_id A\n"
        "    let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)\n"
        "    let cbar  := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)\n"
        "    let C_B   := acc_prefix B h_step\n"
        "    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧\n"
        "    (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =\n"
        "     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧\n"
        "    (sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =\n"
        "     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧\n"
        "    ((c_start i + C_B i) * (c_start k + C_B k) =\n"
        "     c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +\n"
        "     sumN B (fun b => acc_prefix b h_step i * h_step b k + h_step b i * acc_prefix b h_step k + h_step b i * h_step b k)) := by\n"
        "  refine ⟨eq05_fgf_zero_source_normalization E L N M X_traj,\n"
        "          (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k hB hi hk hsymP).1,\n"
        "          eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass,\n"
        "          eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i k⟩\n\n"
        f"end {ns}\n"
    )


def _run_single_lean_step_agent(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    contract: StepContract,
    math_step_result: Dict[str, Any],
    lean_validator: LeanFormalValidator,
    model: Optional[str] = None,
) -> Dict[str, Any]:
    input_payload = {
        "config_id": spec.config_id,
        "dmft_route": spec.dmft_route,
        "active_sectors": list(spec.active_sectors),
        "sampling": spec.sampling,
        "kc": spec.kc,
        "ka": spec.ka,
        "step_code": contract.step_code,
        "step_title": contract.title,
        "certified_step_conclusion_latex": math_step_result["conclusion_latex"],
        "certified_wolfram_wls": math_step_result["wls_script"],
        "required_namespace": f"{spec.config_id}Cert",
        "required_theorem_name": contract.required_lean_theorem,
        "formal_proof_goal_spec": contract.lean_proof_goal_spec,
        "dmft_foundations_api_header": contract.lean_foundation_api_header,
    }

    def _validate(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        if parsed.get("step_code") != contract.step_code:
            return False, f"step_code mismatch: got {parsed.get('step_code')}", None
        lean_code = str(parsed.get("lean_code", "")).strip()
        if "import DMFTFoundations" not in lean_code:
            return False, "Lean 4 module must `import DMFTFoundations`!", None
        if f"namespace {spec.config_id}Cert" not in lean_code:
            return False, f"Lean 4 module must declare `namespace {spec.config_id}Cert`!", None
        if contract.required_lean_theorem not in lean_code:
            return False, f"Lean 4 module must declare and prove `theorem {contract.required_lean_theorem}`!", None
        hygiene_err = _check_lean_cross_module_hygiene(lean_code, contract.step_code, contract.required_lean_theorem)
        if hygiene_err:
            return False, hygiene_err, None

        ok, msg, thms = lean_validator.compile_single_step_module(contract.step_code, lean_code)
        if not ok:
            return False, msg, None
        if contract.required_lean_theorem not in thms:
            return False, f"Required theorem `{contract.required_lean_theorem}` not found in compiled theorems {thms}!", None
        return (
            True,
            msg,
            {
                "step_index": contract.step_index,
                "step_code": contract.step_code,
                "theorem_name": contract.required_lean_theorem,
                "all_theorems": thms,
                "lean_code": lean_code + "\n",
            },
        )

    agent_id = f"Agent_Lean4_{contract.step_code}_{spec.config_id}"
    return engine.invoke_validated_agent(
        agent_id=agent_id,
        stage="Stage3A_Lean4FormalVerification",
        role=f"Independent Lean 4 Formal Verification Agent for {contract.step_code}",
        system_prompt=SYSTEM_PROMPT_LEAN_STEP,
        input_payload=input_payload,
        validator_fn=_validate,
        model=model,
    )


def run_all_lean_step_agents(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    contracts: List[StepContract],
    math_results: List[Dict[str, Any]],
    lean_validator: LeanFormalValidator,
    output_lean_dir: Path,
    max_workers: int = 8,
    model: Optional[str] = None,
) -> Dict[str, Any]:
    math_by_idx = {r["step_index"]: r for r in math_results}

    def _worker(c: StepContract) -> Dict[str, Any]:
        return _run_single_lean_step_agent(
            engine=engine,
            spec=spec,
            contract=c,
            math_step_result=math_by_idx[c.step_index],
            lean_validator=lean_validator,
            model=model,
        )

    with ThreadPoolExecutor(max_workers=min(max_workers, len(contracts))) as pool:
        futures = [pool.submit(_worker, c) for c in contracts]
        records = [f.result() for f in futures]

    records.sort(key=lambda r: r["step_index"])
    step_files = {r["step_code"]: r["lean_code"] for r in records}
    master_code = build_lean_master_chain_source(spec, records)

    ok_chain, full_log = lean_validator.compile_and_audit_full_chain(
        config_id=spec.config_id,
        step_files=step_files,
        master_code=master_code,
        output_lean_dir=output_lean_dir,
    )
    if not ok_chain:
        raise RuntimeError(f"Lean 4 MasterChain verification failed for {spec.config_id}:\n{full_log}")

    return {
        "step_records": records,
        "master_file": str(output_lean_dir / f"MasterChain_{spec.config_id}_DMFT.lean"),
        "verification_log_file": str(output_lean_dir / "verification_log.txt"),
    }
