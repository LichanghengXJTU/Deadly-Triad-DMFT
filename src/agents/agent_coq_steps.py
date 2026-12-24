r"""
Stage 3B — 10 or 11 Independent Coq 8.20 Formal Verification Agents (`CoqStep01`..`CoqStep10/11`):
Every DMFT step has its own dedicated Coq 8.20.1 formal verification agent (completely isolated
from Agent 00, MathStep agents, LeanStep agents, and other CoqStep agents).

Receives Stage 2's certified mathematical conclusion, Wolfram `.wls` identities, and the
read-only `V0001DMFT` / `V0032DMFT` API signature header (NO pre-written `.v` module!),
proving every step's algebraic/analytic equalities (`LHS = RHS`) terminating in `Qed.`
with `0 Admitted`, `0 custom Axiom`, and `0 vacuous conjuncts`, followed by end-to-end
`coqc` compilation and standalone kernel verification via `coqchk -silent -o`.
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
from validators.coq_validator import (
    CoqFormalValidator,
    extract_coq_theorem_closed_prop,
    strip_coq_comments,
)


SYSTEM_PROMPT_COQ_STEP = r"""You are an independent Step-Specific Coq 8.20.1 Formal Verification Agent in a tightly constrained DMFT workflow.
You have ZERO shared memory with any other agent and receive NO pre-written Coq proof body.
Your task is to formally state and prove the assigned DMFT derivation step theorem in Coq 8.20.1, outputting strict JSON:
{
  "step_code": "StepXX",
  "theorem_name": "<exact required_theorem_name>",
  "coq_code": "<complete self-contained Coq .v source terminating with Qed.>"
}

HARD GATEKEEPER CONSTRAINTS (ANY VIOLATION TRIGGERS IMMEDIATE REJECTION):
1. ZERO `Admitted`, ZERO `admit`, ZERO `Axiom`, ZERO `Axioms`, ZERO `Parameter`, ZERO `Parameters`, ZERO `Hypothesis`, ZERO `Hypotheses`, ZERO `Conjecture` anywhere in the code.
2. ANTI-VACUITY GATEKEEPER: Never prove `: True`, `: 0 = 0`, `: 10%nat = 10%nat`, or reflexive `: A = A` conjuncts! Your `Theorem <required_theorem_name>` MUST quantify over mathematical variables (`forall ...`) and prove the genuine `LHS = RHS` (or inequality) identities specified in `formal_proof_goal_spec` corresponding to `certified_step_conclusion_latex`.
3. API, SEMANTIC BINDING & NAMESPACE DISCIPLINE (ENFORCED BY `CoqFormalValidator.validate_step_semantics`):
   - Import ONLY from `Coq` (`From Coq Require Import Reals Lra Psatz.`) and the exact precompiled logical namespaces (`V0001DMFT`, `V0032DMFT`) documented in `coq_foundations_api_header`, followed by `Open Scope R_scope.`.
   - Use ONLY record constructors/projections, definitions, and precompiled theorem names documented in `coq_foundations_api_header` plus standard Coq tactics (`intros`, `split`, `repeat split`, `destruct`, `rewrite`, `replace ... with ... by ring`, `unfold`, `exact`, `apply`, `ring`, `field`, `lra`, `nra`, `reflexivity`, `f_equal`).
   - CROSS-MODULE HYGIENE & NO `Section`/`Variable`:
     * NEVER use `Section`, `Variable`, `Variables`, or `Context` (declaring `Variable D : nat.` inside a `Section` and also quantifying `forall (D : nat)` in `Theorem` fails with `Error: D is already used.`)! Always state top-level `Theorem <required_theorem_name> : forall ..., ...` directly!
     * Because `MasterChain` imports `Step01..Step11` simultaneously AND restates `Theorem <required_theorem_name>`'s proposition inside `MasterChain`, any optional helper `Definition`, `Fixpoint`, `Record`, or `Lemma` other than `Theorem <required_theorem_name>` MUST be prefixed with `<step_code>_` (e.g. `Definition step05_op := ...`) — NEVER mark any helper referenced inside `Theorem <required_theorem_name>`'s type signature as `Local`!
   - ZERO TOY SCALAR `ring` IDENTITIES: In `Step03` through `Step10/11`, pure scalar `ring` identities or `2x2` toy matrices that omit `V0001DMFT` / `V0032DMFT` vector/sum/matrix/expectation operators (`sumN`, `dot`, `blin`, `S_fourier_*`, `S_GA_*`, `CollectiveOP`, `BiStdNormal`, `mat_mul`, `frob_inner`, `eq07..eq48`) are DETERMINISTICALLY REJECTED!
   - MULTI-SECTOR TYPE LOCK: When `active_sectors` has 4 sectors (e.g. `learned` with `eta` or `G2/TC` with `y`), `Step01`, `Step03`, and `Step08` MUST use 4-sector `Param4` (`FGF_Z4`, `S_fourier_4sec_step_LHS`, `dot4`) and MUST NOT degrade to `Param3`! When `active_sectors` has 5 sectors, use `Param5`.
   - BEHAVIOR `B` LOCK: When `behavior == "B"`, `Step01` and `Step09` MUST prove bounded mixture identities (`eq43_behavior_B_mixture_importance_ratio_and_tight_bound`, `1 / (1 - eps) = 4 / 3`) and MUST NOT invoke Behavior-A `eq02_v0001_gaussian_importance_ratio` or `eq22_action_exponent_p2_completion_of_squares`!
   - Close EVERY proof with `Qed.` so `coqc` and standalone `coqchk -silent -o` pass cleanly!
4. COQ 8.20 TACTIC ROBUSTNESS RULES:
   - `ring` vs `field` ON DIVISION (`/`): In Coq `Reals`, `ring.` ONLY works on pure `+`, `-`, `*` and FAILS with `Error: Tactic failure: not a valid ring equation` if ANY `/` or reciprocal `/ x` appears in the goal! Whenever `/` or `/ x` appears (e.g. `eta_pi / sig_pi2`, `/ sqrt (INR N)`, `1 / B_r`), ALWAYS use `field.` (proving each denominator `<> 0` via `lra`, `nra`, or `apply Rgt_not_eq, sqrt_lt_R0; lra`).
   - APPLYING `eq03_v0001_td_residual_decomp` (LEFT vs RIGHT `/ sqrt (INR N)`): Note that `eq03_v0001_td_residual_decomp`'s RHS is LEFT-multiplied `/ sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))`, which is NOT syntactically unifiable with `(...) / sqrt (INR N)` (`(...) * / sqrt (INR N)`) under `exact`! Always either state the RHS with left-multiplied `/ sqrt (INR N) * (...)` OR prove it via `rewrite (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN); field; apply Rgt_not_eq, sqrt_lt_R0; lra.`.
   - SYMMETRY OF HYPOTHESES (`H : a = b` vs expected `b = a`): Use `symmetry; exact H` or `rewrite <- H` rather than passing `H` directly when orientation is reversed.
   - `exp` MONOTONICITY, `Rabs`, & DIVISION INEQUALITIES IN COQ `Reals`:
     - Coq `Reals` does NOT have `exp_le` or `exp_lt`, `Rabs_def2` ONLY accepts STRICT `<` (`Rabs x < a`, NEVER `Rabs x <= a`!), and `Rabs_right` expects `r >= 0` (`Rge`, NOT `0 <= r`). NEVER apply `Rabs_def2` or `Rabs_right` on `<=`!
     - To prove `x <= y -> exp x <= exp y`, use `exp_increasing`:
         `destruct (Rlt_le_dec x y) as [Hlt | Hge]; [left; apply exp_increasing; exact Hlt | assert (Heq : x = y) by lra; rewrite Heq; right; reflexivity].`
     - To deduce `tau ^ 2 <= Btau ^ 2` from `Habs : Rabs tau <= Btau` (with `0 <= Btau`), import `From Coq Require Import Reals Lra Psatz.` and run:
         `assert (Hsq : tau ^ 2 <= Btau ^ 2) by (unfold Rabs in Habs; destruct (Rcase_abs tau); nra).`
     - NEVER call raw `nra` on degree-4 rational expressions with `/` (which fails with `No applicable tactic`)! Instead decompose `- k * u ^ 2 + tau ^ 2 / (2 * D) <= Btau ^ 2 / (2 * D)` (where `0 < D` and `0 < sig_pi`) cleanly via `Rmult_le_pos`, `Rmult_le_compat_r`, and `lra`:
         `set (u := xi + (sig_mu / D) * tau).`
         `assert (Hu2 : 0 <= u ^ 2) by nra.`
         `assert (Hk : 0 <= D / (2 * sig_pi ^ 2)) by (unfold Rdiv; left; apply Rmult_lt_0_compat; [exact HD | apply Rinv_0_lt_compat; nra]).`
         `assert (Hku : 0 <= (D / (2 * sig_pi ^ 2)) * u ^ 2) by (apply Rmult_le_pos; assumption).`
         `assert (Hdiv : tau ^ 2 / (2 * D) <= Btau ^ 2 / (2 * D)) by (unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Hsq]).`
         `lra.`
   - CONJUNCTION GOALS (`A /\ B /\ C`) — CRITICAL COQ `split` vs `eq_refl` TRAP:
     * NEVER use `repeat split.` to decompose a multi-conjunct theorem goal! In Coq, `split` is `constructor 1`, which ALSO applies `eq_refl` to any definitionally convertible `LHS = RHS` conjunct (such as `dirac_eval ... = G t1 (t2 t1)`!), silently closing that conjunct and shifting every subsequent `-` bullet off by one!
     * ALWAYS decompose top-level conjunction goals using `repeat match goal with |- _ /\ _ => split end.` so ONLY `/\` is split and every `-` bullet matches `G1`, `G2`, ... strictly 1-to-1!
   - `sqrt` & BATCH-`B` / KERNEL-SPAN ALGEBRA IN `Reals`: NEVER run `rewrite <- sqrt_sqrt` or `replace (INR N) with (sqrt (INR N) * sqrt (INR N))` when `sqrt` already appears in the goal (which creates nested `sqrt (sqrt ...)` or fails with `Found no subterm matching "sqrt ..."`!).
     * For `gram_from_Phi` kernel-span projection (`Step07`), ALWAYS parameterize by `(inv_sN : R)` with `gram_from_Phi N (inv_sN * inv_sN) Phi` so `unfold gram_from_Phi`, `sumN_scale_l`, `sumN_scale_r`, `sumN_comm`, and `apply sumN_ext; intros; ring` close cleanly with zero `sqrt`!
     * To relate `B_r` and `sqrt B_r` under `0 < B_r`, either parameterize coupling identities directly by `(sb : R)` (`sb <> 0`) with `B_r := sb * sb`, or `set (sb := sqrt B_r)` BEFORE `assert (Hsb_sq : sb * sb = B_r) by (unfold sb; apply sqrt_sqrt; lra); rewrite <- Hsb_sq; field.` so `replace` never touches inside `sqrt`!
   - NONLINEAR RATIONAL INEQUALITIES (`lra`/`nra` WITH `/` OR `Rinv`) & EXACT COQ `Reals` LEMMA NAMES:
     - Both `lra` and `nra` FAIL with `Error: No applicable tactic.` whenever an inequality involves variable division `/` (such as `1 / (1 + r^2) <= 1`, `w / S <= 1`, or `tau ^ 2 / (2 * D) <= B_tau ^ 2 / (2 * D)`). NEVER call `lra` or `nra` directly on `/`! Either unfold `Rdiv` and use positional `apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Hsq]` (NEVER pass named arguments like `(y := ...)` to `Rmult_le_compat_r`!), or clear denominators via `apply (Rmult_le_reg_r D); [lra | replace ((A / D) * D) with A by (field; lra); nra]`.
     * NEVER invent Lean-style names in Coq `Reals`: `exp_add`, `Rle_of_eq`, `Rle_0_square`, and `sumN_le` DO NOT EXIST in Coq 8.20! Use `exp_plus` (for `exp (a + b) = exp a * exp b`), `ln_exp` (for `ln (exp x) = x`), `exp_ln` (for `0 < x -> exp (ln x) = x`), `exp_pos` (for `0 < exp x`), `lra` (for `x = y -> x <= y`), and `assert (H : 0 <= u ^ 2) by (simpl; nra).` (for squares `u ^ 2`).
     * WEIGHTED PARTICLE UPPER BOUND (`sumN Q (fun q => wq q * f q) <= C` when `Hw : sumN Q wq = 1`): NEVER use `Rle_0_minus`! Prove it in 3 lines via `sumN_nonneg_base`, `sumN_minus`, and `sumN_scale_r`:
         `assert (Hdiff : 0 <= sumN Q (fun q => wq q * C - wq q * f q)) by (apply sumN_nonneg_base; intros q Hq; specialize (H_wq q Hq); specialize (H_fq q Hq); nra).`
         `rewrite sumN_minus, sumN_scale_r, Hw in Hdiff; lra.`
   - MULTI-DENOMINATOR `field` CLOSING RULE (CRITICAL FOR `kc=learned` / `ka=learned` MULTI-SECTOR STEPS):
     - In multi-sector configurations (with active `eta` or `y` sectors alongside `w` and `theta_pi`), `field.` on sector-scaling identities (`1 / B_r`, `/ sqrt (INR N)`, `/ sqrt (INR M)`, `eta_pi / sig_pi2`, `1 / (2 * D)`) emits 2, 3, or 4 non-zero denominator obligations (or a conjunction of `<> 0` goals), and `lra.` alone FAILS on `sqrt (INR N) <> 0` (`Error: No applicable tactic.`).
     - NEVER attach a fixed-count tactical bracket `[ ... | ... ]` after `field` (which fails with `Attempt to save an incomplete proof (there are remaining open goals)` whenever `field` generates 3+ obligations)!
     - ALWAYS close `field` obligations uniformly across ALL subgoals using:
         `field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).`
       (Or pre-assert every non-zero denominator `assert (H_nz : denom <> 0)` beforehand and close with `field; repeat split; assumption.`).
   - STRICT 1-TO-1 CONJUNCT ORDERING & IDENTIFIER SHADOWING PROHIBITION:
     * When proving `G1 /\ G2 /\ ...`, run `repeat match goal with |- _ /\ _ => split end.` (NEVER `repeat split.`!) and match each bullet `-` strictly 1-to-1 to the exact goal order declared in your `Theorem`: `eq06_dirac_embedding_elimination` proves ONLY `dirac_eval` Dirac-delta elimination, whereas `eq03_v0001_td_residual_decomp` proves `proj_V` TD-residual decomposition — NEVER apply one to the other's subgoal!
     - NEVER bind a variable named `(R : R)` or `(R : nat)` in `forall` or `let` (e.g., for ensemble count or reward)! Under `Open Scope R_scope`, `R` is Coq's real-number type (`R : Type`), so binding `R` immediately shadows the type `R` and crashes with `The term "R" has type "RbaseSymbolsImpl.R" which should be Set, Prop or Type` on the very next `: R` binder! Always name ensemble/trajectory/reward variables `R_ens`, `R_traj`, or `r_rew`.
   - CONCISE PROOF GENERATION (NO TOKEN TRUNCATION):
     - Keep internal reasoning concise and focused strictly on exact Coq types, term unification, and tactic selection so completion output stays far below the 65,536-token ceiling.
"""


def _normalize_prefixed_coq_helpers(coq_code: str, step_code: str) -> str:
    """Promotes `Local Definition StepXX_foo` (already uniquely prefixed by `<step_code>_`) to public `Definition StepXX_foo` so `MasterChain` can resolve it."""
    sp = re.escape(step_code)
    return re.sub(
        rf"(?m)(^|\.\s+)Local\s+((?:Definition|Fixpoint|Record|Inductive)\s+{sp}_[A-Za-z0-9_']*)",
        r"\1\2",
        coq_code,
        flags=re.I,
    )


def _check_coq_cross_module_hygiene(coq_code: str, step_code: str, required_theorem: str) -> Optional[str]:
    clean = strip_coq_comments(coq_code)
    step_prefix = step_code.lower()
    decl_pat = re.compile(
        r"(?:^|\.\s+)(?P<loc>Local\s+)?(?P<kind>Definition|Fixpoint|Record|Inductive|Lemma|Theorem)\s+(?P<name>[A-Za-z_][A-Za-z0-9_']*)",
        flags=re.M,
    )
    local_helpers: List[str] = []
    for m in decl_pat.finditer(clean):
        loc = (m.group("loc") or "").strip()
        kind = m.group("kind")
        name = m.group("name")
        if name == required_theorem:
            if loc:
                return f"Required Coq theorem `{required_theorem}` MUST NOT be marked `Local`!"
            continue
        if loc:
            local_helpers.append(name)
        elif not name.lower().startswith(step_prefix):
            return (
                f"Cross-module Coq namespace collision risk in `{step_code}`: top-level `{kind} {name}` is global "
                f"and not prefixed with `{step_prefix}_`! Rename it to `{kind} {step_prefix}_{name}` so `MasterChain` "
                "importing Step01..Step11 never shadows symbols."
            )
    if local_helpers:
        try:
            closed_prop = extract_coq_theorem_closed_prop(coq_code, required_theorem)
            for lname in local_helpers:
                if re.search(rf"\b{re.escape(lname)}\b", closed_prop):
                    return (
                        f"`Local` helper `{lname}` is referenced inside public `Theorem {required_theorem}`'s statement, "
                        f"making it invisible to `MasterChain`! Remove `Local` and prefix it as `Definition {step_prefix}_{lname}` (or inline it)."
                    )
        except Exception:
            pass
    return None


def _build_coq_conj_term(thm_names: List[str]) -> str:
    if len(thm_names) == 1:
        return f"(@{thm_names[0]})"
    return f"(conj (@{thm_names[0]})\n    {_build_coq_conj_term(thm_names[1:])})"


def build_coq_master_chain_source(spec: RLConfigSpec, step_records: List[Dict[str, Any]]) -> str:
    """
    Constructs a genuine end-to-end Coq 8.20 `MasterChain` theorem that imports `Step01..StepK`,
    states the full conjunction of every step theorem's closed mathematical proposition, and
    proves it directly via `conj (@step01) (conj (@step02) ...)` so `coqc` and `coqchk -silent -o`
    verify the complete composite derivation chain with 0 Admitted and 0 custom axioms.
    """
    cid = spec.config_id
    ns = f"{cid}Cert"
    ordered = sorted(step_records, key=lambda r: r["step_index"])
    step_mods = " ".join([r["step_code"] for r in ordered])
    checks = "\n".join([f"Check @{r['theorem_name']}." for r in ordered])
    step_props = [extract_coq_theorem_closed_prop(r["coq_code"], r["theorem_name"]) for r in ordered]
    from agents.tracked_projection import projection
    bridge = projection(spec, lean=False)
    proof_names = [r["theorem_name"] for r in ordered]
    if bridge:
        for name in ("trackedBatch", "trackedCovariance"):
            step_props.append(extract_coq_theorem_closed_prop(bridge, name))
            proof_names.append(name)
    conj_goal = " /\\\n  ".join(step_props)
    proof_term = _build_coq_conj_term(proof_names)
    return (
        "From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.\n"
        "From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction "
        "Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.\n"
        "From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.\n"
        f"From {ns} Require Import {step_mods}.\n"
        "Open Scope R_scope.\n\n"
        f"{checks}\n\n"
        f"{bridge}"
        f"Theorem {cid.lower()}_complete_dmft_derivation_certified :\n"
        f"  {conj_goal}.\n"
        "Proof.\n"
        f"  exact {proof_term}.\n"
        "Qed.\n"
    )


def _run_single_coq_step_agent(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    contract: StepContract,
    math_step_result: Dict[str, Any],
    coq_validator: CoqFormalValidator,
    model: Optional[str] = None,
    output_coq_dir: Optional[Path] = None,
    min_source_mtime: Optional[float] = None,
) -> Dict[str, Any]:
    ns_name = f"{spec.config_id}Cert"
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
        "required_theorem_name": contract.required_coq_theorem,
        "formal_proof_goal_spec": contract.coq_proof_goal_spec,
        "coq_foundations_api_header": contract.coq_foundation_api_header,
    }

    def _validate(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        if parsed.get("step_code") != contract.step_code:
            return False, f"step_code mismatch: got {parsed.get('step_code')}", None
        coq_code = _normalize_prefixed_coq_helpers(str(parsed.get("coq_code", "")).strip(), contract.step_code)
        if contract.required_coq_theorem not in coq_code:
            return False, f"Coq module must declare and prove `Theorem {contract.required_coq_theorem}`!", None
        hyg_err = _check_coq_cross_module_hygiene(coq_code, contract.step_code, contract.required_coq_theorem)
        if hyg_err:
            return False, hyg_err, None
        ok_sem, msg_sem = coq_validator.validate_step_semantics(
            spec=spec,
            step_index=contract.step_index,
            step_code=contract.step_code,
            required_theorem=contract.required_coq_theorem,
            conclusion_latex=math_step_result["conclusion_latex"],
            coq_code=coq_code,
        )
        if not ok_sem:
            return False, msg_sem, None
        ok, msg, thms = coq_validator.compile_single_step_module(contract.step_code, coq_code, ns_name=ns_name)
        if not ok:
            return False, msg, None
        if contract.required_coq_theorem not in thms:
            return False, f"Required theorem `{contract.required_coq_theorem}` not found in compiled theorems {thms}!", None
        try:
            _ = extract_coq_theorem_closed_prop(coq_code, contract.required_coq_theorem)
        except Exception as exc:
            return False, f"Could not extract clean closed Coq proposition for MasterChain chaining: {exc}", None
        return (
            True,
            msg,
            {
                "step_index": contract.step_index,
                "step_code": contract.step_code,
                "theorem_name": contract.required_coq_theorem,
                "all_theorems": thms,
                "coq_code": coq_code + "\n",
            },
        )

    agent_id = f"Agent_Coq820_{contract.step_code}_{spec.config_id}"
    cached_vf = (output_coq_dir / f"{contract.step_code}.v") if output_coq_dir is not None else None
    if (
        cached_vf is not None
        and min_source_mtime is not None
        and cached_vf.exists()
        and cached_vf.stat().st_mtime >= min_source_mtime
    ):
        try:
            raw_coq = cached_vf.read_text(encoding="utf-8")
            ok_c, msg_c, norm_c = _validate({"step_code": contract.step_code, "coq_code": raw_coq})
            if ok_c and norm_c is not None:
                engine.record_verified_checkpoint_agent(
                    agent_id=agent_id,
                    stage="Stage3B_Coq820FormalVerification",
                    role=f"Independent Coq 8.20 Formal Verification Agent for {contract.step_code}",
                    output_text=raw_coq,
                    validator_notes=f"[RESUMED-COQ-STEP] {msg_c}",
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
        stage="Stage3B_Coq820FormalVerification",
        role=f"Independent Coq 8.20 Formal Verification Agent for {contract.step_code}",
        system_prompt=scoped_prompt(SYSTEM_PROMPT_COQ_STEP, spec),
        input_payload=input_payload,
        validator_fn=_validate,
        model=model,
    )
    if cached_vf is not None:
        cached_vf.parent.mkdir(parents=True, exist_ok=True)
        cached_vf.write_text(res["coq_code"], encoding="utf-8")
    return res


def run_all_coq_step_agents(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    contracts: List[StepContract],
    math_results: List[Dict[str, Any]],
    coq_validator: CoqFormalValidator,
    output_coq_dir: Path,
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
        return _run_single_coq_step_agent(
            engine=engine,
            spec=spec,
            contract=c,
            math_step_result=math_by_idx[c.step_index],
            coq_validator=coq_validator,
            model=model,
            output_coq_dir=output_coq_dir,
            min_source_mtime=eff_mtime,
        )

    with ThreadPoolExecutor(max_workers=min(max_workers, len(contracts))) as pool:
        futures = [pool.submit(_worker, c) for c in contracts]
        records = [f.result() for f in futures]

    records.sort(key=lambda r: r["step_index"])
    step_files = {r["step_code"]: r["coq_code"] for r in records}
    req_step_thms = [c.required_coq_theorem for c in sorted(contracts, key=lambda x: x.step_index)]
    master_code = build_coq_master_chain_source(spec, records)

    ok_chain, full_log = coq_validator.compile_and_audit_full_chain(
        config_id=spec.config_id,
        step_files=step_files,
        master_code=master_code,
        output_coq_dir=output_coq_dir,
        required_step_theorems=req_step_thms,
    )
    if not ok_chain:
        raise RuntimeError(f"Coq 8.20 MasterChain verification failed for {spec.config_id}:\n{full_log}")

    return {
        "step_records": records,
        "master_file": str(output_coq_dir / f"MasterChain_{spec.config_id}_DMFT.v"),
        "verification_log_file": str(output_coq_dir / "verification_log.txt"),
    }
