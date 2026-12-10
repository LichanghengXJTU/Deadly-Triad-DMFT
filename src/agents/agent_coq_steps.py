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
from typing import Any, Dict, List, Optional, Tuple

from core.config_catalog import RLConfigSpec
from core.stateless_agent import StatelessAgentEngine
from schemas.step_contracts import StepContract
from validators.coq_validator import CoqFormalValidator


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
3. API DISCIPLINE:
   - Import ONLY from `Coq` (`From Coq Require Import Reals Lra Psatz.`) and the exact precompiled logical namespaces (`V0001DMFT`, `V0032DMFT`) documented in `coq_foundations_api_header`, followed by `Open Scope R_scope.`.
   - Use ONLY record constructors/projections, definitions, and precompiled theorem names documented in `coq_foundations_api_header` plus standard Coq tactics (`intros`, `split`, `repeat split`, `destruct`, `rewrite`, `replace ... with ... by ring`, `unfold`, `exact`, `apply`, `ring`, `field`, `lra`, `nra`, `reflexivity`, `f_equal`).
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
   - CONJUNCTION GOALS (`A /\ B /\ C`): ALWAYS run `repeat split.` (or `split; [ ... | ... ]`) to decompose a conjunction goal BEFORE applying `exact (...)` on any individual conjunct!
   - `sqrt` & BATCH-`B` ALGEBRA IN `Reals`: NEVER run `rewrite <- sqrt_sqrt` on a bare variable `b` (which fails with `Found no subterm matching "sqrt b"` or creates nested `sqrt (sqrt b * sqrt b)`). To relate `B_r` and `sqrt B_r` under `0 < B_r`, use:
       `assert (Hsb_pos : 0 < sqrt B_r) by (apply sqrt_lt_R0; lra).`
       `assert (Hsb_sq : sqrt B_r * sqrt B_r = B_r) by (apply sqrt_sqrt; lra).`
       `replace B_r with (sqrt B_r * sqrt B_r) by exact Hsb_sq.`
       `field; repeat split; lra.`
     (Or parameterize coupling identities directly by `sb := sqrt B_r` with `sb <> 0` so `field` solves them in 1 step!)
   - NONLINEAR RATIONAL INEQUALITIES (`lra`/`nra` WITH `/` OR `Rinv`) & EXACT COQ `Reals` LEMMA NAMES:
     - Both `lra` and `nra` FAIL with `Error: No applicable tactic.` whenever an inequality involves variable division `/` (such as `1 / (1 + r^2) <= 1`, `w / S <= 1`, or `tau ^ 2 / (2 * D) <= B_tau ^ 2 / (2 * D)`). NEVER call `lra` or `nra` directly on `/`! Either unfold `Rdiv` and use positional `apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Hsq]` (NEVER pass named arguments like `(y := ...)` to `Rmult_le_compat_r`!), or clear denominators via `apply (Rmult_le_reg_r D); [lra | replace ((A / D) * D) with A by (field; lra); nra]`.
     - NEVER invent Lean-style names in Coq `Reals`: `exp_add`, `Rle_of_eq`, and `Rle_0_square` DO NOT EXIST in Coq 8.20! Use `exp_plus` (for `exp (a + b) = exp a * exp b`), `ln_exp` (for `ln (exp x) = x`), `exp_ln` (for `0 < x -> exp (ln x) = x`), `exp_pos` (for `0 < exp x`), `lra` (for `x = y -> x <= y`), and `assert (H : 0 <= u ^ 2) by (simpl; nra).` (for squares `u ^ 2`).
   - MULTI-DENOMINATOR `field` CLOSING RULE (CRITICAL FOR `kc=learned` / `ka=learned` MULTI-SECTOR STEPS):
     - In multi-sector configurations (with active `eta` or `y` sectors alongside `w` and `theta_pi`), `field.` on sector-scaling identities (`1 / B_r`, `/ sqrt (INR N)`, `/ sqrt (INR M)`, `eta_pi / sig_pi2`, `1 / (2 * D)`) emits 2, 3, or 4 non-zero denominator obligations (or a conjunction of `<> 0` goals), and `lra.` alone FAILS on `sqrt (INR N) <> 0` (`Error: No applicable tactic.`).
     - NEVER attach a fixed-count tactical bracket `[ ... | ... ]` after `field` (which fails with `Attempt to save an incomplete proof (there are remaining open goals)` whenever `field` generates 3+ obligations)!
     - ALWAYS close `field` obligations uniformly across ALL subgoals using:
         `field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).`
       (Or pre-assert every non-zero denominator `assert (H_nz : denom <> 0)` beforehand and close with `field; repeat split; assumption.`).
   - STRICT 1-TO-1 CONJUNCT ORDERING & IDENTIFIER SHADOWING PROHIBITION:
     - When proving `G1 /\ G2 /\ ...`, run `repeat split.` and match each bullet `-` strictly 1-to-1 to the exact goal order declared in your `Theorem`: `eq06_dirac_embedding_elimination` proves ONLY `dirac_eval` Dirac-delta elimination, whereas `eq03_v0001_td_residual_decomp` proves `proj_V` TD-residual decomposition — NEVER apply one to the other's subgoal!
     - NEVER bind a variable named `(R : R)` or `(R : nat)` in `forall` or `let` (e.g., for ensemble count or reward)! Under `Open Scope R_scope`, `R` is Coq's real-number type (`R : Type`), so binding `R` immediately shadows the type `R` and crashes with `The term "R" has type "RbaseSymbolsImpl.R" which should be Set, Prop or Type` on the very next `: R` binder! Always name ensemble/trajectory/reward variables `R_ens`, `R_traj`, or `r_rew`.
   - CONCISE PROOF GENERATION (NO TOKEN TRUNCATION):
     - Keep internal reasoning concise and focused strictly on exact Coq types, term unification, and tactic selection so completion output stays far below the 65,536-token ceiling.
"""


def build_coq_master_chain_source(spec: RLConfigSpec, step_records: List[Dict[str, Any]]) -> str:
    cid = spec.config_id
    ns = f"{cid}Cert"
    step_mods = " ".join([r["step_code"] for r in step_records])
    checks = "\n".join([f"Check {r['theorem_name']}." for r in step_records])
    return (
        "From Coq Require Import Reals Lra.\n"
        f"From {ns} Require Import {step_mods}.\n"
        "From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.\n"
        "Open Scope R_scope.\n\n"
        f"{checks}\n\n"
        f"Theorem {cid.lower()}_complete_dmft_derivation_certified :\n"
        "  forall (Omega : Type) (E : NormExpectation Omega)\n"
        "         (L N M D B S_cnt : nat) (X_traj : Omega -> nat -> Param3)\n"
        "         (P A Q1 : Mat) (bbar p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)\n"
        "         (c_start : Vec) (h_step : nat -> Vec) (Phi M1 M2 : Mat) (inv_N : R) (i k : nat),\n"
        "    (0 < B)%nat -> (i < D)%nat -> (k < D)%nat ->\n"
        "    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->\n"
        "    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->\n"
        "    let B_r   := INR B in\n"
        "    let R_mat := mat_mul D P (mat_trans A) in\n"
        "    let APA   := mat_mul D (mat_mul D A P) (mat_trans A) in\n"
        "    let bbT   := mat_outer bbar bbar in\n"
        "    let I_p_A := mat_add mat_id A in\n"
        "    let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in\n"
        "    let cbar  := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in\n"
        "    let C_B   := acc_prefix B h_step in\n"
        "    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\\\n"
        "    (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =\n"
        "     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\\\n"
        "    (sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =\n"
        "     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) /\\\n"
        "    ((c_start i + C_B i) * (c_start k + C_B k) =\n"
        "     c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +\n"
        "     sumN B (fun b => acc_prefix b h_step i * h_step b k + h_step b i * acc_prefix b h_step k + h_step b i * h_step b k)) /\\\n"
        "    (frob_inner N (span_cov S_cnt N inv_N Phi M1) (span_cov S_cnt N inv_N Phi M2) =\n"
        "     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>\n"
        "       gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2 * gram_from_Phi N inv_N Phi s2 t2 * M2 t1 t2))))).\n"
        "Proof.\n"
        "  intros Omega E L N M D B S_cnt X_traj P A Q1 bbar p0 p1 mu0 mu1 W0 W1 c_start h_step Phi M1 M2 inv_N i k HB Hi Hk HsymP Hmass.\n"
        "  destruct (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k HB Hi Hk HsymP) as [Heq30 _].\n"
        "  repeat split.\n"
        "  - exact (eq05_fgf_zero_source_normalization E L N M X_traj).\n"
        "  - exact Heq30.\n"
        "  - exact (eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k Hmass).\n"
        "  - exact (eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i k).\n"
        "  - exact (eq32_highdim_frobenius_gram_isometry S_cnt N inv_N Phi M1 M2).\n"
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
) -> Dict[str, Any]:
    ns_name = f"{spec.config_id}Cert"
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
        "required_theorem_name": contract.required_coq_theorem,
        "formal_proof_goal_spec": contract.coq_proof_goal_spec,
        "coq_foundations_api_header": contract.coq_foundation_api_header,
    }

    def _validate(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        if parsed.get("step_code") != contract.step_code:
            return False, f"step_code mismatch: got {parsed.get('step_code')}", None
        coq_code = str(parsed.get("coq_code", "")).strip()
        if contract.required_coq_theorem not in coq_code:
            return False, f"Coq module must declare and prove `Theorem {contract.required_coq_theorem}`!", None
        ok, msg, thms = coq_validator.compile_single_step_module(contract.step_code, coq_code, ns_name=ns_name)
        if not ok:
            return False, msg, None
        if contract.required_coq_theorem not in thms:
            return False, f"Required theorem `{contract.required_coq_theorem}` not found in compiled theorems {thms}!", None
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
    return engine.invoke_validated_agent(
        agent_id=agent_id,
        stage="Stage3B_Coq820FormalVerification",
        role=f"Independent Coq 8.20 Formal Verification Agent for {contract.step_code}",
        system_prompt=SYSTEM_PROMPT_COQ_STEP,
        input_payload=input_payload,
        validator_fn=_validate,
        model=model,
    )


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
) -> Dict[str, Any]:
    math_by_idx = {r["step_index"]: r for r in math_results}

    def _worker(c: StepContract) -> Dict[str, Any]:
        return _run_single_coq_step_agent(
            engine=engine,
            spec=spec,
            contract=c,
            math_step_result=math_by_idx[c.step_index],
            coq_validator=coq_validator,
            model=model,
        )

    with ThreadPoolExecutor(max_workers=min(max_workers, len(contracts))) as pool:
        futures = [pool.submit(_worker, c) for c in contracts]
        records = [f.result() for f in futures]

    records.sort(key=lambda r: r["step_index"])
    step_files = {r["step_code"]: r["coq_code"] for r in records}
    master_code = build_coq_master_chain_source(spec, records)

    ok_chain, full_log = coq_validator.compile_and_audit_full_chain(
        config_id=spec.config_id,
        step_files=step_files,
        master_code=master_code,
        output_coq_dir=output_coq_dir,
    )
    if not ok_chain:
        raise RuntimeError(f"Coq 8.20 MasterChain verification failed for {spec.config_id}:\n{full_log}")

    return {
        "step_records": records,
        "master_file": str(output_coq_dir / f"MasterChain_{spec.config_id}_DMFT.v"),
        "verification_log_file": str(output_coq_dir / "verification_log.txt"),
    }
