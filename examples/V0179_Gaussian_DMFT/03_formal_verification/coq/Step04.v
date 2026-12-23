From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0179_step04_gaussian_bilinear_expansion :
  forall (D K_dim N_b : nat) (L_mat Mbil : Mat) (q Jvec : Vec)
         (Kvar Jcurr : R),
    exp ((1 / 2) * Kvar * Jcurr ^ 2) *
      exp (- ((1 / 2) * Kvar * Jcurr ^ 2)) = 1
    /\ - (1 / 2) *
         sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
       - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\ - (1 / 2) *
         dot N_b (fun i => sumN N_b (fun j => Mbil i j * Jvec j)) Jvec =
       - (1 / 2) *
         sumN N_b (fun i =>
           sumN N_b (fun j => Mbil i j * Jvec j * Jvec i)).
Proof.
  intros D K_dim N_b L_mat Mbil q Jvec Kvar Jcurr.
  repeat match goal with |- _ /\ _ => split end.
  - set (A := (1 / 2) * Kvar * Jcurr ^ 2).
    change (exp A * exp (- A) = 1).
    rewrite <- exp_plus.
    rewrite Rplus_opp_r.
    apply exp_0.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot.
    assert (Hsum :
      sumN N_b (fun i =>
        (sumN N_b (fun j => Mbil i j * Jvec j)) * Jvec i) =
      sumN N_b (fun i =>
        sumN N_b (fun j => Mbil i j * Jvec j * Jvec i))).
    { apply sumN_ext. intros i Hi.
      symmetry.
      apply sumN_scale_r. }
    rewrite Hsum.
    reflexivity.
Qed.
