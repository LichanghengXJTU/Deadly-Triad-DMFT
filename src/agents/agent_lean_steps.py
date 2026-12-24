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
from schemas.route_scope import scoped_prompt
from core.stateless_agent import StatelessAgentEngine
from schemas.step_contracts import StepContract
from validators.lean_validator import LeanFormalValidator, extract_lean_theorem_closed_prop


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
   - CRITICAL: Because `MasterChain` imports `ActiveProof.Step01`..`Step11` into the same `<required_namespace>` AND restates `theorem <required_theorem_name>`'s type signature inside `MasterChain`, EVERY optional local helper declaration (`def`, `abbrev`, `structure`, `inductive`, `lemma`, `theorem`) other than `theorem <required_theorem_name>` MUST be prefixed with `<step_code>_` (e.g., `def step05_matMul2 ...`, NOT `private` if referenced anywhere in `theorem <required_theorem_name>`'s type signature!) so cross-step imports NEVER collide AND `MasterChain` can resolve every symbol in your theorem statement!
   - `theorem <required_theorem_name> ... := by ...` (MUST be public — NOT `private`!)
   - `end <required_namespace>`
4. API & SEMANTIC BINDING DISCIPLINE (STRICTLY ENFORCED BY `LeanFormalValidator.validate_step_semantics`):
   - Use ONLY types, definitions, and theorem signatures listed in `dmft_foundations_api_header` plus standard Lean 4.15 + Mathlib tactics (`exact`, `constructor`, `refine`, `rw`, `calc`, `ring`, `linarith`, `nlinarith`, `field_simp`, `norm_num`, `dsimp only`, `unfold`, `apply sumN_ext`, `intro`). Do NOT invent unverified `DMFTFoundations` identifier names!
   - ZERO TOY SCALAR IDENTITIES: In `Step03` through `Step10/11`, pure scalar `ring` identities or `2x2` toy matrices that omit `DMFTFoundations` vector/sum/matrix/expectation operators (`sumN`, `dot`, `blin`, `S_fourier_*`, `S_GA_*`, `CollectiveOP`, `BiStdNormal`, `mat_mul`, `frob_inner`, `eq07..eq48`) are DETERMINISTICALLY REJECTED!
   - MULTI-SECTOR TYPE LOCK: When `active_sectors` has 4 sectors (e.g. `learned` with `eta` or `G2/TC` with `y`), `Step01`, `Step03`, and Gaussian `Step08` MUST use 4-sector `Param4` (`FGF_Z4`, `S_fourier_4sec_step_LHS`, `dot4`) and MUST NOT degrade to `Param3`! When `active_sectors` has 5 sectors, use `Param5` (`FGF_Z5`, `dot5`).
   - BEHAVIOR `B` LOCK: When `behavior == "B"`, `Step01` and `Step09` MUST prove bounded mixture identities (`eq43_behavior_B_mixture_importance_ratio_and_tight_bound`, `1 / (1 - eps) = 4 / 3`) and MUST NOT invoke Behavior-A `eq02_v0001_gaussian_importance_ratio` or `eq22_action_exponent_p2_completion_of_squares`!
5. LEAN 4.15 TACTIC & EXPLICIT-ARGUMENT ROBUSTNESS RULES:
   - EXPLICIT ARGUMENTS IN `DMFTFoundations`: Precompiled theorems in `DMFTFoundations` (`eq02..eq48`) take EXPLICIT parameters (`L N M B ...`). NEVER write `exact eq07b_multi_iteration_fourier_split` without passing arguments when parameters are already introduced in your theorem context — ALWAYS either use `apply eq07b_multi_iteration_fourier_split` OR pass all explicit arguments `exact eq07b_multi_iteration_fourier_split L N M B ...`!
   - `Real.sqrt` & BATCH-`B` ALGEBRA: `ring` and `field_simp` treat `Real.sqrt (B : ℝ)` as an opaque atom and do NOT automatically simplify `Real.sqrt (B : ℝ) ^ 2` or `Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)` to `(B : ℝ)`. Whenever proving batch-`B` coupling identities (`cw = kw / Real.sqrt B`, etc. under `hB : 0 < B`), first establish `have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B`, `have hBsq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt hB0`, and `have hBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) := Real.mul_self_sqrt hB0`, rewrite via `rw` / `calc`, or parameterize coupling identities directly by `sB : ℝ` (`hsB : sB ≠ 0`) with `B_r := sB ^ 2` so `field_simp; ring` closes in 1 line!
   - NO TRAILING TACTICS: Never leave extra tactics after a goal is already closed (`no goals to be solved`).
"""


def _normalize_prefixed_lean_helpers(lean_code: str, step_code: str) -> str:
    """Promotes `private def stepXX_foo` (already uniquely prefixed by `<step_code>_`) to public `def stepXX_foo` so `MasterChain` can resolve it."""
    sp = re.escape(step_code)
    return re.sub(
        rf"(?m)^(\s*(?:@\[[^\]]*\]\s*)*)private\s+((?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+{sp}_[A-Za-z0-9_']*)",
        r"\1\2",
        lean_code,
        flags=re.I,
    )


def _check_lean_cross_module_hygiene(lean_code: str, step_code: str, required_theorem: str) -> Optional[str]:
    """Rejects non-private, unprefixed top-level helpers OR `private` helpers referenced in the public theorem statement."""
    step_prefix = step_code.lower()
    decl_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?P<priv>private\s+|protected\s+)?(?:noncomputable\s+)?"
        r"(?P<kind>def|abbrev|structure|inductive|class|lemma|theorem)\s+(?P<name>[A-Za-z_][A-Za-z0-9_']*)"
    )
    private_helpers: List[str] = []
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
        if priv.startswith("private"):
            private_helpers.append(name)
        elif not name.lower().startswith(step_prefix):
            return (
                f"Cross-module namespace collision risk in `{step_code}`: top-level `{kind} {name}` is public and not "
                f"prefixed with `{step_prefix}_`! Rename it to public `{kind} {step_prefix}_{name}` so `MasterChain` "
                "importing Step01..Step11 never collides."
            )
    if private_helpers:
        try:
            closed_prop = extract_lean_theorem_closed_prop(lean_code, required_theorem)
            for pname in private_helpers:
                if re.search(rf"\b{re.escape(pname)}\b", closed_prop):
                    return (
                        f"`private` helper `{pname}` is referenced inside public `theorem {required_theorem}`'s type signature, "
                        f"making it invisible to `MasterChain`! Remove `private` and prefix it as `def {step_prefix}_{pname}` (or inline it)."
                    )
        except Exception:
            pass
    return None


def build_lean_master_chain_source(spec: RLConfigSpec, step_records: List[Dict[str, Any]]) -> str:
    """
    Constructs a genuine end-to-end Lean 4 `MasterChain` theorem that imports `ActiveProof.Step01..StepK`,
    assembles the exact closed mathematical proposition of EVERY certified step theorem, and proves their
    end-to-end conjunction by explicitly invoking every step theorem `<vxxxx>_step01_...` .. `<vxxxx>_stepK_...`.
    """
    cid = spec.config_id
    ns = f"{cid}Cert"
    ordered = sorted(step_records, key=lambda r: r["step_index"])
    imports = "\n".join([f"import ActiveProof.{r['step_code']}" for r in ordered])
    checks = "\n".join([f"#check @{ns}.{r['theorem_name']}" for r in ordered])
    step_props = [extract_lean_theorem_closed_prop(r["lean_code"], r["theorem_name"]) for r in ordered]
    from agents.tracked_projection import projection
    bridge = projection(spec, lean=True)
    proof_names = [r["theorem_name"] for r in ordered]
    if bridge:
        for name in ("trackedBatch", "trackedCovariance"):
            step_props.append(extract_lean_theorem_closed_prop(bridge, name))
            proof_names.append(name)
    # The NGQ and tracking chains include additional moment and projection theorems.
    # Scope the finite elaborator budget to that theorem. Kernel checks are unchanged.
    scope = "set_option maxHeartbeats 2000000 in\n" if len(ordered) == 11 or bridge else ""
    conj_goal = " ∧\n    ".join(step_props)
    tuple_proof = ",\n          ".join(proof_names)
    return (
        "import DMFTFoundations\n"
        f"{imports}\n\n"
        "noncomputable section\n"
        f"namespace {ns}\n"
        "open DMFTFoundations\n\n"
        f"{checks}\n\n"
        f"{bridge}"
        f"{scope}theorem {cid.lower()}_complete_dmft_derivation_certified :\n"
        f"    {conj_goal} := by\n"
        f"  exact ⟨{tuple_proof}⟩\n\n"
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
    output_lean_dir: Optional[Path] = None,
    min_source_mtime: Optional[float] = None,
) -> Dict[str, Any]:
    input_payload = {
        "config_id": spec.config_id,
        "behavior": spec.behavior,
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
        lean_code = _normalize_prefixed_lean_helpers(str(parsed.get("lean_code", "")).strip(), contract.step_code)
        if "import DMFTFoundations" not in lean_code:
            return False, "Lean 4 module must `import DMFTFoundations`!", None
        if f"namespace {spec.config_id}Cert" not in lean_code:
            return False, f"Lean 4 module must declare `namespace {spec.config_id}Cert`!", None
        if contract.required_lean_theorem not in lean_code:
            return False, f"Lean 4 module must declare and prove `theorem {contract.required_lean_theorem}`!", None
        hygiene_err = _check_lean_cross_module_hygiene(lean_code, contract.step_code, contract.required_lean_theorem)
        if hygiene_err:
            return False, hygiene_err, None

        ok_sem, msg_sem = lean_validator.validate_step_semantics(
            spec=spec,
            step_index=contract.step_index,
            step_code=contract.step_code,
            required_theorem=contract.required_lean_theorem,
            conclusion_latex=math_step_result["conclusion_latex"],
            lean_code=lean_code,
        )
        if not ok_sem:
            return False, msg_sem, None

        ok, msg, thms = lean_validator.compile_single_step_module(contract.step_code, lean_code)
        if not ok:
            return False, msg, None
        if contract.required_lean_theorem not in thms:
            return False, f"Required theorem `{contract.required_lean_theorem}` not found in compiled theorems {thms}!", None
        try:
            _ = extract_lean_theorem_closed_prop(lean_code, contract.required_lean_theorem)
        except Exception as exc:
            return False, f"Could not extract clean closed proposition for MasterChain chaining: {exc}", None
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
    cached_lf = None
    if output_lean_dir is not None:
        cand_root = output_lean_dir / f"{contract.step_code}.lean"
        cand_act = output_lean_dir / "ActiveProof" / f"{contract.step_code}.lean"
        cached_lf = cand_root if cand_root.exists() else (cand_act if cand_act.exists() else cand_root)
    if (
        cached_lf is not None
        and min_source_mtime is not None
        and cached_lf.exists()
        and cached_lf.stat().st_mtime >= min_source_mtime
    ):
        try:
            raw_lean = cached_lf.read_text(encoding="utf-8")
            ok_c, msg_c, norm_c = _validate({"step_code": contract.step_code, "lean_code": raw_lean})
            if ok_c and norm_c is not None:
                engine.record_verified_checkpoint_agent(
                    agent_id=agent_id,
                    stage="Stage3A_Lean4FormalVerification",
                    role=f"Independent Lean 4 Formal Verification Agent for {contract.step_code}",
                    output_text=raw_lean,
                    validator_notes=f"[RESUMED-LEAN-STEP] {msg_c}",
                    prompt_tokens=0,
                    completion_tokens=0,
                    latency_seconds=0.0,
                    attempt_count=1,
                )
                return norm_c
        except Exception:
            pass

    res = engine.invoke_validated_agent(
        agent_id=agent_id,
        stage="Stage3A_Lean4FormalVerification",
        role=f"Independent Lean 4 Formal Verification Agent for {contract.step_code}",
        system_prompt=scoped_prompt(SYSTEM_PROMPT_LEAN_STEP, spec),
        input_payload=input_payload,
        validator_fn=_validate,
        model=model,
    )
    if cached_lf is not None:
        cached_lf.parent.mkdir(parents=True, exist_ok=True)
        cached_lf.write_text(res["lean_code"], encoding="utf-8")
    return res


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
    min_source_mtime: Optional[float] = None,
    per_step_source_mtimes: Optional[Dict[str, float]] = None,
) -> Dict[str, Any]:
    math_by_idx = {r["step_index"]: r for r in math_results}

    def _worker(c: StepContract) -> Dict[str, Any]:
        eff_mtime = (
            per_step_source_mtimes.get(c.step_code)
            if per_step_source_mtimes is not None
            else min_source_mtime
        )
        return _run_single_lean_step_agent(
            engine=engine,
            spec=spec,
            contract=c,
            math_step_result=math_by_idx[c.step_index],
            lean_validator=lean_validator,
            model=model,
            output_lean_dir=output_lean_dir,
            min_source_mtime=eff_mtime,
        )

    with ThreadPoolExecutor(max_workers=min(max_workers, len(contracts))) as pool:
        futures = [pool.submit(_worker, c) for c in contracts]
        records = [f.result() for f in futures]

    records.sort(key=lambda r: r["step_index"])
    step_files = {r["step_code"]: r["lean_code"] for r in records}
    req_step_thms = [c.required_lean_theorem for c in sorted(contracts, key=lambda x: x.step_index)]
    master_code = build_lean_master_chain_source(spec, records)

    ok_chain, full_log = lean_validator.compile_and_audit_full_chain(
        config_id=spec.config_id,
        step_files=step_files,
        master_code=master_code,
        output_lean_dir=output_lean_dir,
        required_step_theorems=req_step_thms,
    )
    if not ok_chain:
        raise RuntimeError(f"Lean 4 MasterChain verification failed for {spec.config_id}:\n{full_log}")

    return {
        "step_records": records,
        "master_file": str(output_lean_dir / f"MasterChain_{spec.config_id}_DMFT.lean"),
        "verification_log_file": str(output_lean_dir / "verification_log.txt"),
    }
