From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0012_step06_macro_action_three_part_split :
  forall (B : nat) (Kkin SAC c : R) (G : nat -> R),
    (Kkin + sumN B (fun b => c * G b))
    + SAC
    + sumN B (fun b => - (c * G b))
    = Kkin + SAC.
Proof.
  intros B Kkin SAC c G.
  assert (Hneg :
    sumN B (fun b => - (c * G b))
    = - sumN B (fun b => c * G b)).
  {
    replace (- sumN B (fun b => c * G b))
      with ((-1) * sumN B (fun b => c * G b)) by ring.
    rewrite <- (sumN_scale_l B (-1) (fun b => c * G b)).
    apply sumN_ext.
    intros b Hb.
    ring.
  }
  rewrite Hneg.
  ring.
Qed.
