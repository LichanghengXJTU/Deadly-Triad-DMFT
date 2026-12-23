From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0261_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : Vec)
         (N : nat) (K : nat -> nat -> R) (J : Vec),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (sumN N (fun a => J a * sumN N (fun b => K a b * J b))
       = sumN N (fun b => J b * sumN N (fun a => K a b * J a))).
Proof.
  intros D K_dim L_mat q N K J.
  repeat match goal with |- ?P /\ ?Q => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hleft :
      sumN N (fun a => J a * sumN N (fun b => K a b * J b))
      = sumN N (fun a => sumN N (fun b => J a * (K a b * J b)))).
    { apply sumN_ext; intros a Ha.
      symmetry.
      apply sumN_scale_l. }
    assert (Hright :
      sumN N (fun b => J b * sumN N (fun a => K a b * J a))
      = sumN N (fun b => sumN N (fun a => J b * (K a b * J a)))).
    { apply sumN_ext; intros b Hb.
      symmetry.
      apply sumN_scale_l. }
    rewrite Hleft, Hright.
    rewrite (sumN_comm N N (fun a b => J a * (K a b * J b))).
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros a Ha.
    ring.
Qed.
