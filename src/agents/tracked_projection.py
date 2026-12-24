"""Connect the TD / D physical transition to the charge and moment identities."""
from pathlib import Path

from core.config_catalog import RLConfigSpec

TEMPLATES = Path(__file__).resolve().parents[1] / "templates" / "formal"


def projection(spec: RLConfigSpec, lean: bool) -> str:
    if (spec.objective, spec.solver, spec.behavior) != ("J", "TD", "D"):
        return ""
    ext = "lean" if lean else "v"
    common = (TEMPLATES / f"TrackedProjection.{ext}").read_text()
    modes = {"unit": "1", "fixed": "fixedK q b", "exact": "exactK q b",
             "learned": "learnedK q b", "trace": "traceK q b"}
    kc, ka = modes[spec.kc], modes[spec.ka]
    learned = spec.has_learned_eta
    rows = "cw cp cm rho td residual" + (" cf interest nextK" if learned else "")
    rows += "".join(f" {kind}K" for kind in sorted({spec.kc, spec.ka} - {"unit"}))
    rates = "ew ep em pull sigmaPi" + (" ef discount" if learned else "")
    visits = "s t" if learned else "s"
    bound = ("∀ q b, b < B → {} q b < S" if lean
             else "forall q b, (b < B)%nat -> ({} q b < S)%nat")
    premises = " ".join(f"(h{key} : {bound.format(key)})" for key in visits.split())
    n, vec, mat, maps, real = (("ℕ", "Vec", "Mat", "ℕ → ℕ → ℕ", "ℝ") if lean
                               else ("nat", "nat -> R", "nat -> nat -> R", "nat -> nat -> nat", "R"))
    denom = "(B : ℝ)" if lean else "(INR B)"
    op = " ∧\n    " if lean else " /\\\n    "
    bindings = [
        f"gw := fun q b => ew * ({kc}) * rho q b * td q b / {denom}",
        f"gp := fun q b => ep * ({ka}) * rho q b * td q b * residual q b / (sigmaPi^2 * {denom})",
        "gm := fun (_ _ : " + n + ") => (0 : " + real + ")",
        "lp := fun q j => (1-ep*pull)*cp q j + (ep*pull)*cm q j",
        "lm := fun q j => em*cp q j + (1-em)*cm q j",
    ]
    identities = [
        "trackedCharge S B phi cw gw s q = trackedOld S phi cw q + trackedDraw B phi gw s q",
        "trackedCharge S B psi lp gp s q = (1-ep*pull)*trackedOld S psi cp q + "
        "(ep*pull)*trackedOld S psi cm q + trackedDraw B psi gp s q",
        "trackedCharge S B psi lm gm s q = em*trackedOld S psi cp q + (1-em)*trackedOld S psi cm q",
    ]
    if learned:
        bindings.append("gf := fun q b => ef * (interest q b + discount * rho q b * learnedK q b "
                        f"- nextK q b) / {denom}")
        identities.append("trackedCharge S B psi cf gf t q = trackedOld S psi cf q + trackedDraw B psi gf t q")
    theorem = "theorem" if lean else "Theorem"
    lines = [common, f"{theorem} trackedBatch (S B q : {n}) (phi psi : {vec}) ({rows} : {mat})",
             f"    ({rates} : {real}) ({visits} : {maps})", f"    {premises} :"]
    for item in bindings:
        lines.append("    let " + item + ("" if lean else " in"))
    lines.append("    " + op.join(identities))
    if lean:
        lines.append("""    := by
  dsimp only
  refine ⟨trackedProject S B phi cw _ s hs q, ?_, """ + ("?_, trackedProject S B psi cf _ t ht q⟩" if learned else "?_⟩") + """
  · rw [trackedProject _ _ _ _ _ _ hs, trackedLinear]
  · rw [trackedProject _ _ _ _ _ _ hs, trackedLinear]
    simp only [trackedDraw, mul_zero, sumN_zero, add_zero]
""")
    else:
        last = "  split.\n" if learned else ""
        lines.append(""".
Proof.
  cbv zeta.
  split. { apply trackedProject. exact hs. }
  split. { rewrite (trackedProject _ _ _ _ _ _ hs), trackedLinear. reflexivity. }
""" + last + """  { rewrite (trackedProject _ _ _ _ _ _ hs), trackedLinear.
    unfold trackedDraw.
    assert (Hz : sumN B (fun b => psi (s q b) * 0) = 0).
    { transitivity (sumN B (fun _ => 0)); [|apply sumN_zero].
      apply sumN_ext. intros. ring. }
    rewrite Hz. ring. }
""" + ("  apply trackedProject. exact ht.\n" if learned else "") + "Qed.\n")
    return "\n".join(lines)
