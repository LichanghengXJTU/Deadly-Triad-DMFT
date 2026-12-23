From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0202_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : Vec)
         (K4 : Mat) (J4 : Vec),
    (- (1 / 2) *
       sumN K_dim
         (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       dot 4 J4 (fun b => sumN 4 (fun c => K4 b c * J4 c))
       = - (1 / 2) *
         sumN 4 (fun a => sumN 4 (fun b => K4 a b * J4 a * J4 b))).
Proof.
  intros D K_dim L_mat q K4 J4.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hsum :
      dot 4 J4 (fun b => sumN 4 (fun c => K4 b c * J4 c)) =
      sumN 4 (fun a => sumN 4 (fun b => K4 a b * J4 a * J4 b))).
    { unfold dot.
      apply sumN_ext; intros a Ha.
      rewrite <- (sumN_scale_l 4 (J4 a) (fun b => K4 a b * J4 b)).
      apply sumN_ext; intros b Hb.
      ring. }
    rewrite Hsum.
    reflexivity.
Qed.
