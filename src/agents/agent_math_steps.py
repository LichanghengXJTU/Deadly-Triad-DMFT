r"""
Stage 2 — Sequentially Chained Independent Math + Wolfram Mathematica Symbolic Agents
(`MathStep01` -> `MathStep02` -> ... -> `MathStep10/11`):

Enforces genuine causal step-by-step DMFT derivation:
  1. Strict Zero-Memory Isolation + Causal Step Chaining: Every step agent runs as a fresh
     stateless HTTPS call (`[system, user]`), receiving ONLY Stage 1's certified microscopic
     equation system (`M1..Mk`) and the IMMEDIATELY PRECEDING step's certified derivation
     output (`previous_step_certified_conclusion` & `previous_step_certified_wls`) — ZERO
     pre-written `reference_*_anchor` answer spoon-feeding!
  2. Triple Deterministic Gatekeeper on Every Step:
     - `SymbolRegistryValidator`: strict adherence to `master_symbol_registry.json`.
     - `DMFTStructuralValidator`: active multi-sector completeness (`w, \theta^\pi, \theta^\mu, [y], [\eta]`),
       dynamic multiplier & Markov-bridge preservation, causal step-to-step continuity, and
       formal mathematical invariants on the final **Macroscopic Dynamical Evolution Equation**
       and **Macroscopic Noise Evolution Matrix Equation** (symmetry, batch-`B` `1/B` vs `(B-1)/B`
       scaling, total covariance law, and multi-sector Gram-Frobenius trace isometry).
     - `WolframSymbolicValidator`: Anti-Tautology AST check (rejecting `0`, `A - A`, and
       `LHS - Expand[LHS]`), symbolic reduction to `0`, and 3-point rational numerical spot-checks.
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from core.config_catalog import RLConfigSpec
from core.stateless_agent import StatelessAgentEngine
from schemas.step_contracts import StepContract
from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.symbol_validator import SymbolRegistryValidator
from validators.wolfram_validator import WolframSymbolicValidator


SYSTEM_PROMPT_MATH_STEP = r"""You are an independent Step-Specific Mathematical & Wolfram Mathematica Symbolic Derivation Agent in a tightly constrained DMFT workflow.
You have ZERO shared memory with Agent 00 or any other step agent, and you receive NO pre-baked reference answers.
You must genuinely derive the assigned DMFT step from `initial_microscopic_equations` and `previous_step_certified_conclusion`, verify your identities symbolically in Wolfram Language (`.wls`), and output a single valid JSON object:
{
  "step_code": "StepXX",
  "derivation_chain_summary": "<concise mathematical explanation (>= 80 chars) of the exact transformations connecting the previous step's equations to this step's conclusion>",
  "conclusion_latex": "<aligned LaTeX math conclusion lines for this step ONLY>",
  "wls_script": "<executable Wolfram Language .wls symbolic verification script>"
}

HARD GATEKEEPER CONSTRAINTS (ANY VIOLATION TRIGGERS IMMEDIATE REJECTION):
1. STRICT LATEX SYMBOL REGISTRY LOCK (`conclusion_latex`):
   - `conclusion_latex` is injected directly inside `\\[ \\begin{aligned} ... \\end{aligned} \\]`, so use `&=` alignment and `\\\\` line breaks, with ZERO outer `\\[`, `\\]`, `$`, `\\begin{aligned}`, or narrative prose sentences outside `\mathrm{...}` / `\text{...}`.
   - Break multi-part equations cleanly across 2-4 aligned lines (`\\\\`) so no single rendered math line exceeds landscape A4 box margins (`Overfull \\hbox <= 25pt`).
   - Every backslash command `\\cmd` MUST appear in `allowed_latex_commands` and every variable root MUST appear in `allowed_base_identifiers`.
   - FORBIDDEN UNREGISTERED MACROS: NEVER write `\\C`, `\\R`, `\\N`, `\\Z`, `\\Q`, `\\abs`, `\\norm`, `\\def`, `\\diag`, or `\\DeclareMathOperator` (use `\\mathbb{R}`, `\\mathbb{C}`, `\\Longrightarrow`, `\\rightarrow`, `\\to`, `\\| ... \\|_2`, `\\lVert ... \\rVert_2`, `\\operatorname{diag}`).
   - MULTI-LETTER IDENTIFIERS & SUBSCRIPT SPACING: Wrap every multi-letter descriptive word/label in `\\mathrm{...}` or `\\text{...}` (e.g., `\\mathcal{S}_{\\mathrm{macro}}`, `v_{\\mathrm{crit}}`, `D_n^{\\mathrm{HST}}`). ALWAYS put braces or a space after subscripts before the next symbol (`P_n A_n^\\top`, NEVER `P_nA_n^\\top`).

2. STRICT DMFT STRUCTURAL & MULTI-SECTOR INVARIANTS (`DMFTStructuralValidator`):
   - Satisfy EVERY item in `structural_obligations`!
   - NEVER drop active parameter sectors (`active_sectors`, e.g., when `has_learned_eta=true`, carry `\\eta_n`, `f_{\\eta,n}`, `c_\\eta`, `V_{w\\eta,n}`, `V_{\\eta\\eta,n}` through the derivation; when `has_aux_y=true`, carry `y_n`, `c_y`), NEVER replace dynamic `exact` multiplier `f^*(s_{n,b})` with `1`, and NEVER use i.i.d.-only formulas when `sampling` is `"M"` or `"T"` (must include Markov transition kernel `P_\\mu` / per-state conditional moments `(p_{\\sigma,n}(s), \\mu_{\\sigma,n}(s), W_{\\sigma,n}(s))` / `P_\\mu^B` forward-backward bridge).
   - On the final step (`Step10` for `GAUSSIAN_10_STEP`, `Step10/11` for `NGQ_11_STEP`), `conclusion_latex` MUST explicitly present BOTH the closed **Macroscopic Dynamical Evolution Equation** AND the closed **Macroscopic Noise Evolution Matrix Equation**, preserving formal matrix transpose symmetry (`^\\top`), `\\frac{1}{B}` innovation scaling, two-phase / state-conditional total covariance, and multi-sector Gram-Frobenius trace isometry `\\|P_{ab,n}\\|_F^2 = \\tr(K_a V_{ab,n} K_b V_{ab,n}^\\top)`.

3. STRICT ANTI-TAUTOLOGY WOLFRAM `.wls` SYMBOLIC KERNEL DSL (`wls_script`):
   - Write ONLY flat sequential statements `varName = <expr>;` and `AssertZero["<exact_tag>", Simplify[<lhs> - <rhs>]];` (or `Expand[<lhs> - <rhs>]`).
   - ANTI-TAUTOLOGY GATEKEEPER: NEVER pass literal `0`, `A - A`, or `LHS - Expand[LHS]` (or `RHS = Expand[LHS]; AssertZero[..., LHS - RHS]`)! Every `AssertZero` MUST construct two genuinely distinct algebraic/matrix/integral representations `LHS` and `RHS` as specified in `wls_assertion_specs`.
   - FORBIDDEN WOLFRAM CONSTRUCTS: Do NOT use `ClearAll`, `Clear`, `Remove`, `$Assumptions`, `Assuming`, `Module`, `Block`, `With`, delayed definitions `:=`, pure functions `# &`, `Sum[...]`, `Subscript[...]`, or underscores `_` inside variable names (use alphanumeric identifiers ONLY such as `sigpi`, `sigmu`, `Ndim`, `Mdim`, `Bbatch`, `Xhatw`, `Xhateta`, `Kpp`, `Kss`).
   - ALLOWED WOLFRAM PRIMITIVES ONLY: `DeclarePositive["a", "b"]`, `+`, `-`, `*`, `/`, `^`, `Sqrt[...]`, `Exp[...]`, `Log[...]`, `Expand[...]`, `Simplify[...]`, `FullSimplify[...]`, `Together[...]`, `Factor[...]`, `D[f, x]`, `Integrate[expr, {x, -Infinity, Infinity}]`, `ReplaceAll` (`expr /. {a -> b}`), `GaussianExpectation1D[poly, x, mu, var]`, `WickExpectation2D[poly, x, y, mux, muy, cxx, cxy, cyy]`, 2D matrix literals `{{a, b}, {c, d}}` (column vectors as 2D `{{u1}, {u2}}`), `Dot[A, B, ...]`, `Transpose[M]`, `Inverse[M]`, `Det[M]`, `Tr[M]`, `M[[i, j]]`, and `AssertZero["<tag>", <expr>]`.
   - Call `AssertZero["<tag>", <expr>]` for EVERY tag in `required_wls_assertions`.
"""


def _run_single_math_step_agent(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    contract: StepContract,
    micro_eqs: List[Dict[str, str]],
    prev_step_conclusion: str,
    prev_step_derivation_notes: str,
    prev_step_wls: str,
    symbol_validator: SymbolRegistryValidator,
    structural_validator: DMFTStructuralValidator,
    wolfram_validator: WolframSymbolicValidator,
    step_out_dir: Path,
    model: Optional[str] = None,
) -> Dict[str, Any]:
    input_payload = {
        "config_spec": {
            "config_id": spec.config_id,
            "objective": spec.objective,
            "solver": spec.solver,
            "behavior": spec.behavior,
            "sampling": spec.sampling,
            "kc": spec.kc,
            "ka": spec.ka,
            "dmft_route": spec.dmft_route,
            "active_sectors": list(spec.active_sectors),
            "has_emphatic_trace": spec.has_emphatic_trace,
            "has_aux_y": spec.has_aux_y,
            "has_learned_eta": spec.has_learned_eta,
            "has_tracked_beta": spec.has_tracked_beta,
        },
        "step_index": contract.step_index,
        "step_code": contract.step_code,
        "step_title": contract.title,
        "math_objective": contract.math_objective,
        "structural_obligations": list(contract.structural_obligations),
        "required_wls_assertions": list(contract.required_wls_assertions),
        "wls_assertion_specs": dict(contract.wls_assertion_specs),
        "allowed_base_identifiers": symbol_validator.allowed_roots_list,
        "allowed_latex_commands": symbol_validator.allowed_cmds_list,
        "authorized_multi_char_tags": symbol_validator.authorized_tags_list,
        "initial_microscopic_equations": micro_eqs,
        "previous_step_certified_conclusion": prev_step_conclusion,
        "previous_step_derivation_chain": prev_step_derivation_notes,
        "previous_step_certified_wls": prev_step_wls,
    }

    def _validate(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        if parsed.get("step_code") != contract.step_code:
            return False, f"step_code mismatch: got {parsed.get('step_code')}, expected {contract.step_code}", None
        deriv_notes = str(parsed.get("derivation_chain_summary", "")).strip()
        ltx = str(parsed.get("conclusion_latex", "")).strip()
        wls = str(parsed.get("wls_script", "")).strip()

        ok_sym, msg_sym = symbol_validator.validate_latex_formula(ltx, f"{spec.config_id}_{contract.step_code}")
        if not ok_sym:
            return False, msg_sym, None

        ok_struct, msg_struct = structural_validator.validate_math_step(
            spec=spec,
            step_index=contract.step_index,
            step_code=contract.step_code,
            conclusion_latex=ltx,
            prev_step_latex=prev_step_conclusion,
            derivation_notes=deriv_notes,
        )
        if not ok_struct:
            return False, msg_struct, None

        for req_tag in contract.required_wls_assertions:
            if f'"{req_tag}"' not in wls and f"'{req_tag}'" not in wls:
                return False, f"Missing required Wolfram AssertZero tag `{req_tag}` in wls_script!", None

        ok_wls, msg_wls, checks = wolfram_validator.verify_wls_script(wls, f"{spec.config_id}_{contract.step_code}")
        if not ok_wls:
            return False, msg_wls, None

        normalized = {
            "step_index": contract.step_index,
            "step_code": contract.step_code,
            "slot_key": contract.slot_key,
            "title": contract.title,
            "derivation_chain_summary": deriv_notes,
            "conclusion_latex": ltx,
            "wls_script": wls,
            "structural_audit_summary": msg_struct,
            "wolfram_verification_summary": msg_wls,
            "wolfram_checks": checks,
        }
        return (
            True,
            f"SymbolRegistry + DMFTStructuralAudit + WolframKernel ({len(checks)} non-tautological AssertZero checks) passed.",
            normalized,
        )

    agent_id = f"Agent{contract.step_index:02d}_MathWolfram_{contract.step_code}_{spec.config_id}"
    res = engine.invoke_validated_agent(
        agent_id=agent_id,
        stage="Stage2_MathAndWolframDerivation",
        role=f"Sequentially Chained Math & Wolfram Symbolic Agent for {contract.step_code}",
        system_prompt=SYSTEM_PROMPT_MATH_STEP,
        input_payload=input_payload,
        validator_fn=_validate,
        model=model,
    )

    step_out_dir.mkdir(parents=True, exist_ok=True)
    (step_out_dir / f"{contract.step_code}_derivation.wls").write_text(res["wls_script"] + "\n", encoding="utf-8")
    (step_out_dir / f"{contract.step_code}_conclusion.tex").write_text(res["conclusion_latex"] + "\n", encoding="utf-8")
    (step_out_dir / f"{contract.step_code}_verified.json").write_text(
        json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    return res


def run_all_math_step_agents(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    contracts: List[StepContract],
    micro_eqs: List[Dict[str, str]],
    symbol_validator: SymbolRegistryValidator,
    wolfram_validator: WolframSymbolicValidator,
    structural_validator: Optional[DMFTStructuralValidator] = None,
    output_dir: Path,
    max_workers: int = 1,
    model: Optional[str] = None,
) -> List[Dict[str, Any]]:
    """
    Executes Stage 2 strictly SEQUENTIALLY (`Step 01 -> Step 02 -> ... -> Step 10/11`) so each
    isolated stateless step agent derives its equations directly from the previous step's
    certified output rather than pre-baked parallel reference strings.
    """
    _ = max_workers  # Sequential causal step-chaining enforced by design
    struct_val = structural_validator or DMFTStructuralValidator()
    results: List[Dict[str, Any]] = []

    prev_conclusion = ""
    prev_notes = "Stage 1 Certified Initial Microscopic RL Equation System (M1..Mk)"
    prev_wls = ""

    for contract in contracts:
        step_res = _run_single_math_step_agent(
            engine=engine,
            spec=spec,
            contract=contract,
            micro_eqs=micro_eqs,
            prev_step_conclusion=prev_conclusion,
            prev_step_derivation_notes=prev_notes,
            prev_step_wls=prev_wls,
            symbol_validator=symbol_validator,
            structural_validator=struct_val,
            wolfram_validator=wolfram_validator,
            step_out_dir=output_dir,
            model=model,
        )
        results.append(step_res)
        prev_conclusion = step_res["conclusion_latex"]
        prev_notes = step_res["derivation_chain_summary"]
        prev_wls = step_res["wls_script"]

    return results
