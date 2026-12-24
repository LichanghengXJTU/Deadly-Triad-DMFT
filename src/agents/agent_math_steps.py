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
from schemas.route_scope import scoped_prompt
from validators.operator_alignment import audit_text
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

Use earlier_verified_formulas to track the original definitions, source convention, time indices,
and active terms. Preserve a real source outside the imaginary Fourier phase; retain terminal sources.
For quenched features, contractions sum over all pairs of visits including successor states.
Propagate the same parameter update once per batch. Insert one constraint per independent variable.
HARD GATEKEEPER CONSTRAINTS (ANY VIOLATION TRIGGERS IMMEDIATE REJECTION):
1. STRICT LATEX SYMBOL REGISTRY & SINGLE-LINE-FIRST LAYOUT (`conclusion_latex`):
   - `conclusion_latex` is injected directly inside `\\[ \\begin{aligned} ... \\end{aligned} \\]`, so use `&=` alignment and `\\\\` line breaks, with ZERO outer `\\[`, `\\]`, `$`, `\\begin{aligned}`, or narrative prose sentences outside `\mathrm{...}` / `\text{...}` / `\textbf{...}`.
   - SINGLE-LINE FIRST RULE ("Single-line first, two lines only if needed"):
     * Every independent mathematical equation that fits within one landscape A4 line (`<= 190` LaTeX chars) MUST be written on ONE clean single line!
     * ONLY when a single equation is physically too wide to fit on one line (`> 190` LaTeX chars), wrap it at most ONCE into TWO lines at a main binary operator (`=`, `+`, `-`) using `\\\\ &\\quad + ...` (only multi-sector block matrices `\\begin{pmatrix}...\\end{pmatrix}` / `\\begin{bmatrix}...\\end{bmatrix}` or `\\begin{cases}...\\end{cases}` may naturally use matrix rows).
     * NEVER split a short or medium equation into 3+ fragmented aligned lines, and keep every physical line within landscape A4 margins (`Overfull \\hbox <= 1.0pt`).
   - Every backslash command `\\cmd` MUST appear in `allowed_latex_commands` and every variable root MUST appear in `allowed_base_identifiers`.
   - FORBIDDEN UNREGISTERED MACROS: NEVER write `\\C`, `\\R`, `\\N`, `\\Z`, `\\Q`, `\\abs`, `\\norm`, `\\def`, `\\diag`, or `\\DeclareMathOperator` (use `\\mathbb{R}`, `\\mathbb{C}`, `\\Longrightarrow`, `\\rightarrow`, `\\to`, `\\| ... \\|_2`, `\\lVert ... \\rVert_2`, `\\operatorname{diag}`).
   - MULTI-LETTER IDENTIFIERS & SUBSCRIPT SPACING: Wrap every multi-letter descriptive word/label in `\\mathrm{...}` or `\\text{...}` (e.g., `\\mathcal{S}_{\\mathrm{macro}}`, `v_{\\mathrm{crit}}`, `D_n^{\\mathrm{HST}}`). ALWAYS put braces or a space after subscripts before the next symbol (`P_n A_n^\\top`, NEVER `P_nA_n^\\top`).

2. STRICT DMFT STRUCTURAL & DUAL-CORE FINAL EQUATION INVARIANTS (`DMFTStructuralValidator`):
   - Satisfy EVERY item in `structural_obligations`!
   - UNIQUE SIGN & MULTI-SECTOR FIDELITY: Keep `\\tau_{n,b} = m_{\\mu,n}(s_{n,b}) - m_{\\pi,n}(s_{n,b})` unique across all steps; carry ALL active sectors (`\\eta_n` with `f_{\\eta,n}(s) = 1 + \\eta_n^\\top\\psi(s)/\\sqrt{M}` when `has_learned_eta=true`; `y_n` when `has_aux_y=true`); separate ambient parameter dimensions from S coordinates per moving sector. Use P(s'|s,a) before integrating over actions. Sampling M carries the last state into the next batch, while T resets to p_0 each batch. For B/T/D update P_mu and its stationary q with the policy. Distinguish q from the path marginal.
   - For exact weights in the final step differentiate f_n^*=d/q componentwise, including -d \\partial q/q^2 for dynamic q. With row laws and fixed p_0, \\partial d = \\gamma d (\\partial P_{\\pi_n}) (I - \\gamma P_{\\pi_n})^{-1}. Transpose the entire identity for column laws.
   - BEHAVIOR `B` STRICT BAN: When `behavior == "B"`, NEVER write Behavior-A `\\exp(\\tau^2/h)`, NEVER write `v_s < h/2 = 0.68` or `h - 2C_{\\tau\\tau}`, and NEVER write `1/\\varepsilon` or `4`! Always enforce `0 < \\rho_{n,b} \\le \\frac{1}{1-\\varepsilon} = \\frac{4}{3}`.
   - EXPLICIT DUAL CORE FINAL LANDING: On the final step (`Step10` for `GAUSSIAN_10_STEP`, `Step11` for `NGQ_11_STEP`), `conclusion_latex` MUST explicitly conclude with two self-contained, clearly labeled core equations:
     1) `&\\textbf{(I) Closed Macroscopic Dynamical Evolution Equation:}` explicitly writing BOTH `\\bar{X}_{n+1}^{\\mathrm{macro}} = ...` AND `\\bar{m}_{n+1}^{\\mathrm{macro}}(s) = ...` (or `\\bar{c}_{n+1}^{\\mathrm{macro}} = ...` / `\\bar{z}_{n+1}^{(R)} = ...`) in terms of step-`n` state;
     2) `&\\textbf{(II) Microscopic Noise Covariance Matrix Evolution Equation:}` give P at n+1 with the Gram trace isometry. Gaussian routes give the full joint update and the specified response decomposition. NGQ uses the propagated weighted measure with its own Bessel correction. For M and T retain within-path cross terms.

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
    prior_formulas: Optional[dict] = None,
    model: Optional[str] = None,
    min_source_mtime: Optional[float] = None,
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
        "earlier_verified_formulas": prior_formulas or {},
        "previous_step_certified_conclusion": prev_step_conclusion,
        "previous_step_derivation_chain": prev_step_derivation_notes,
        "previous_step_certified_wls": prev_step_wls,
    }

    def _validate(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        if parsed.get("step_code") != contract.step_code:
            return False, f"step_code mismatch: got {parsed.get('step_code')}, expected {contract.step_code}", None
        deriv_notes = str(parsed.get("derivation_chain_summary", "")).strip()
        ltx = str(parsed.get("conclusion_latex", "")).strip(" \n")
        wls = str(parsed.get("wls_script", "")).strip()

        issues = audit_text(spec, contract.step_code, wls, "wls")
        if issues:
            return False, " | ".join(issues), None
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

        if not set(contract.required_wls_assertions).issubset(checks):
            return False, "Missing executed Wolfram assertion", None
        ok_wsem, msg_wsem = wolfram_validator.verify_step_semantics(
            spec=spec,
            step_index=contract.step_index,
            step_code=contract.step_code,
            conclusion_latex=ltx,
            wls_code=wls,
        )
        if not ok_wsem:
            return False, msg_wsem, None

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
    cached_jf = step_out_dir / f"{contract.step_code}_verified.json"
    if min_source_mtime is not None and cached_jf.exists() and cached_jf.stat().st_mtime >= min_source_mtime:
        try:
            raw_cached = cached_jf.read_text(encoding="utf-8")
            parsed_cached = json.loads(raw_cached)
            ok_c, msg_c, norm_c = _validate(parsed_cached)
            if ok_c and norm_c is not None:
                engine.record_verified_checkpoint_agent(
                    agent_id=agent_id,
                    stage="Stage2_MathAndWolframDerivation",
                    role=f"Sequentially Chained Math & Wolfram Symbolic Agent for {contract.step_code}",
                    output_text=raw_cached,
                    validator_notes=f"[RESUMED-STEP] {msg_c}",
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
        stage="Stage2_MathAndWolframDerivation",
        role=f"Sequentially Chained Math & Wolfram Symbolic Agent for {contract.step_code}",
        system_prompt=scoped_prompt(SYSTEM_PROMPT_MATH_STEP, spec),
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
    min_source_mtime: Optional[float] = None,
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
    allow_step_cache = min_source_mtime is not None
    chain_mtime = min_source_mtime

    for contract in contracts:
        if (output_dir.parent / "00_audit" / "hold").is_file():
            raise RuntimeError("Review pending. Resume from stage 2 after the correction.")
        cached_jf = output_dir / f"{contract.step_code}_verified.json"
        use_mtime = chain_mtime if (allow_step_cache and cached_jf.exists()) else None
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
            prior_formulas={r["step_code"]: r["conclusion_latex"] for r in results[:-1]},
            model=model,
            min_source_mtime=use_mtime,
        )
        if use_mtime is None:
            allow_step_cache = False
        else:
            chain_mtime = max(float(chain_mtime or 0.0), cached_jf.stat().st_mtime)
        results.append(step_res)
        prev_conclusion = step_res["conclusion_latex"]
        prev_notes = step_res["derivation_chain_summary"]
        prev_wls = step_res["wls_script"]

    return results
