r"""
Stage 1 — Agent 00 (`MicroEquationAgent`):
Stateless, isolated agent that derives the unique 1-to-1 initial microscopic RL equation
system (`M1..Mk`) for any of the 1,584 RL configurations (`V0001`-`V1584`) from its algorithmic
operator specification, without pre-written blueprint spoon-feeding.
Certified by `SymbolRegistryValidator` + `DMFTStructuralValidator.validate_micro_system`.
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from core.config_catalog import RLConfigSpec
from schemas.route_scope import scoped_prompt
from core.stateless_agent import StatelessAgentEngine
from schemas.step_contracts import build_micro_operator_specification, policy_fields_latex
from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.symbol_validator import SymbolRegistryValidator


SYSTEM_PROMPT_AGENT00 = r"""You are Agent00_MicroRLSystem, an isolated mathematical formulation agent in a tightly constrained Dynamical Mean-Field Theory (DMFT) workflow.
You have ZERO shared memory with any other agent and receive NO pre-written formula answers.
Your task: derive from first principles the unique 1-to-1 initial microscopic reinforcement learning equation system for the given configuration specification in strict JSON format:
{
  "config_id": "Vxxxx",
  "dmft_route": "GAUSSIAN_10_STEP or NGQ_11_STEP",
  "equation_count": <exact integer expected_micro_eq_count>,
  "active_sectors": ["w", "theta_pi", "theta_mu", ...],
  "new_subscripted_symbols": [{"symbol": "...", "base_root": "...", "meaning": "..."}],
  "equations": [
    {"eq_id": "M1", "role": "...", "latex": "..."},
    ...
  ]
}

HARD GATEKEEPER CONSTRAINTS (ANY VIOLATION TRIGGERS IMMEDIATE REJECTION):
1. MASTER SYMBOL REGISTRY LOCK:
   - Every backslash command `\\cmd` MUST belong to `allowed_latex_commands`, and every mathematical variable root MUST belong to `allowed_base_identifiers`.
   - NEVER invent unregistered LaTeX macros such as `\\C`, `\\R`, `\\N`, `\\Z`, `\\Q`, `\\abs`, `\\norm`, `\\def`, or `\\DeclareMathOperator` (use `\\mathbb{R}`, `\\mathbb{C}`, `\\lVert ... \\rVert` or `\\| ... \\|` instead).
   - Wrap every multi-letter descriptive label or subscript word in `\\mathrm{...}` or `\\text{...}` (e.g., `r_{\\mathrm{ext},n,b}`), and ALWAYS leave spaces or braces after subscripts (`w_n^\\top \\phi(s_{n,b})`, NEVER fuse tokens like `P_nA_n`).
2. RAW MATH BODY & SINGLE-LINE COMPACTNESS:
   - Do NOT wrap `latex` strings in `$`, `\\[ ... \\]`, or `\\begin{equation}`.
   - SINGLE-LINE FIRST RULE: Write each microscopic equation `M1..Mk` on ONE clean single line whenever it fits within landscape A4 width (`<= 190` LaTeX chars); wrap into at most TWO lines at a main `+` or `-` operator ONLY if physically wider than one line. NEVER split a short equation into 3+ fragmented lines!
3. EXACT 1-TO-1 ALGORITHMIC, DIMENSIONAL & SIGN FIDELITY (`DMFTStructuralValidator`):
   - Output EXACTLY `expected_micro_eq_count` equations labeled `M1` .. `M<expected_micro_eq_count>` following `operator_specification.required_equation_order`.
   - MANDATORY COEFFICIENT & DIMENSIONAL LOCKS:
     * `M1` (Critic) AND the TD residual equation `\\Delta_{n,b}` MUST explicitly carry `1/\\sqrt{N}` on `\\phi(s) \\in \\mathbb{R}^N`.
     * `M2` (Target Actor) MUST explicitly carry BOTH `1/\\sigma_\\pi^2` Gaussian score scaling AND `1/\\sqrt{M}` on `\\psi(s) \\in \\mathbb{R}^M`.
     * Policy mean fields MUST explicitly carry `1/\\sqrt{M}` and the initial offset `b_\\mu` (`= \\delta_m` with 0.3 as reference), evolved as specified in the operator rule. Use `{policy_fields}`.
     * UNIQUE SIGN CONVENTION: `\\tau_{n,b} = m_{\\mu,n}(s_{n,b}) - m_{\\pi,n}(s_{n,b})` and `R_{n,b} = a_{n,b} - m_{\\pi,n}(s_{n,b})` (NEVER reverse to `m_\\pi - m_\\mu`!).
     * MULTIPLIERS `(k_c, k_a)`: simplify `unit` directly to `1` (do NOT leave abstract `k_c` or `k_a` in `M1`/`M2`!); write `k_0(s_{n,b})` for `fixed`; `f_n^*(s_{n,b})` for `exact`; `F_{n,b}` for `trace`; and for `learned` MUST explicitly include the `1 +` baseline offset: `f_{\\eta,n}(s) = 1 + \\eta_n^\\top\\psi(s)/\\sqrt{M}`. State interest `i(s)` / `i_n(s)` enters ONLY `F_{n,b+1}` (`trace`) and `\\eta_{n+1}` (`learned`) — NEVER multiply `1`, `k_0`, or `f_n^*` by `i(s)` in `M1`/`M2`!
     * Include the sampling law in the TD residual equation. Use P(s'|s,a) given the action and P_mu(s'|s) after marginalizing it. For M carry the final state to the next batch. For T explicitly reset the first state uniformly at each outer step.
     * BEHAVIOR `B` (`\\varepsilon = 0.25`): write `\\mu_n(a\\mid s) = (1-\\varepsilon)\\pi_n(a\\mid s) + \\varepsilon\\mu_0(a\\mid s)`, retain variance prefactor `\\sigma_\\mu / \\sigma_\\pi` in `L_{n,b} = (\\sigma_\\mu/\\sigma_\\pi)\\exp(-R_{n,b}^2/(2\\sigma_\\pi^2) + (R_{n,b}-\\tau_{n,b})^2/(2\\sigma_\\mu^2))`, write `\\rho_{n,b} = L_{n,b}/((1-\\varepsilon)L_{n,b}+\\varepsilon) \\in (0, \\frac{1}{1-\\varepsilon}] = (0, \\frac{4}{3}]` (NEVER write `1/\\varepsilon` or `4`!), and note dynamic per-step `P_{\\mu_n}, q_{\\mu_n}`.
"""


def run_agent00_micro_equations(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    registry_path: Path,
    symbol_validator: SymbolRegistryValidator,
    structural_validator: Optional[DMFTStructuralValidator] = None,
    output_dir: Path,
    model: Optional[str] = None,
) -> Dict[str, Any]:
    struct_val = structural_validator or DMFTStructuralValidator()
    op_spec = build_micro_operator_specification(spec)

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
            "expected_micro_eq_count": spec.expected_micro_eq_count,
            "has_emphatic_trace": spec.has_emphatic_trace,
            "has_aux_y": spec.has_aux_y,
            "has_learned_eta": spec.has_learned_eta,
            "has_tracked_beta": spec.has_tracked_beta,
        },
        "operator_specification": op_spec,
        "allowed_base_identifiers": symbol_validator.allowed_roots_list,
        "allowed_latex_commands": symbol_validator.allowed_cmds_list,
        "authorized_multi_char_tags": symbol_validator.authorized_tags_list,
    }

    def _validate(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        if parsed.get("config_id") != spec.config_id:
            return False, f"config_id mismatch: got {parsed.get('config_id')}, expected {spec.config_id}", None
        eqs = parsed.get("equations")
        if not isinstance(eqs, list) or len(eqs) != spec.expected_micro_eq_count:
            return (
                False,
                f"Expected exactly {spec.expected_micro_eq_count} microscopic equations, got {len(eqs) if isinstance(eqs, list) else 'non-list'}",
                None,
            )
        norm_eqs: List[Dict[str, str]] = []
        for idx, item in enumerate(eqs, start=1):
            if not isinstance(item, dict) or item.get("eq_id") != f"M{idx}":
                return False, f"Equation {idx} must have eq_id='M{idx}'", None
            ltx = str(item.get("latex", "")).strip(" \n")
            ok, msg = symbol_validator.validate_latex_formula(ltx, f"{spec.config_id}_M{idx}")
            if not ok:
                return False, msg, None
            norm_eqs.append({"eq_id": f"M{idx}", "role": str(item.get("role", "")), "latex": ltx})

        ok_st, msg_st = struct_val.validate_micro_system(spec, norm_eqs)
        if not ok_st:
            return False, msg_st, None

        from validators.operator_alignment import audit_micro_symbols
        issues = audit_micro_symbols(spec, parsed.get("new_subscripted_symbols", []))
        if issues:
            return False, " | ".join(issues), None

        normalized = {
            "config_id": spec.config_id,
            "dmft_route": spec.dmft_route,
            "active_sectors": list(spec.active_sectors),
            "equation_count": spec.expected_micro_eq_count,
            "new_subscripted_symbols": parsed.get("new_subscripted_symbols", []),
            "equations": norm_eqs,
        }
        return True, f"Symbol Registry + {msg_st}", normalized

    result = engine.invoke_validated_agent(
        agent_id=f"Agent00_MicroRLSystem_{spec.config_id}",
        stage="Stage1_MicroscopicEquations",
        role="Initial Microscopic RL Equation System Formulator",
        system_prompt=scoped_prompt(SYSTEM_PROMPT_AGENT00.replace("{policy_fields}", policy_fields_latex(spec).replace("\\", "\\\\")), spec),
        input_payload=input_payload,
        validator_fn=_validate,
        model=model,
    )

    output_dir.mkdir(parents=True, exist_ok=True)
    (output_dir / f"{spec.config_id}_microscopic_equations.json").write_text(
        json.dumps(result, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    tex_lines = [f"% {spec.config_id} Certified Microscopic RL Equation System ({spec.expected_micro_eq_count} Equations)"]
    for e in result["equations"]:
        tex_lines.append(f"% {e['eq_id']}: {e['role']}\n{e['latex']}\n")
    (output_dir / f"{spec.config_id}_microscopic_equations.tex").write_text("\n".join(tex_lines), encoding="utf-8")
    return result
