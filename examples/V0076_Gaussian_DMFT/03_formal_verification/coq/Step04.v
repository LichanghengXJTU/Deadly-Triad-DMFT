From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0076_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (Gram : Mat) (J : Vec),
    - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) * dot K_dim J (fun a => sumN K_dim (fun b => Gram a b * J b))
      = - sumN K_dim (fun a => sumN K_dim (fun b => (1 / 2) * (J a * Gram a b * J b))).
Proof.
  intros D K_dim L_mat q Gram J.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot.
    assert (Hscale_inner : forall a, sumN K_dim (fun b => (1 / 2) * (J a * Gram a b * J b))
      = (1 / 2) * sumN K_dim (fun b => J a * Gram a b * J b)).
    { intros a. rewrite sumN_scale_l. reflexivity. }
    assert (Houter_scale : sumN K_dim (fun a => sumN K_dim (fun b => (1 / 2) * (J a * Gram a b * J b)))
      = (1 / 2) * sumN K_dim (fun a => sumN K_dim (fun b => J a * Gram a b * J b))).
    {
      transitivity (sumN K_dim (fun a => (1 / 2) * sumN K_dim (fun b => J a * Gram a b * J b))).
      - apply sumN_ext; intros a Ha. apply Hscale_inner.
      - apply sumN_scale_l.
    }
    assert (Hdist : sumN K_dim (fun a => J a * sumN K_dim (fun b => Gram a b * J b))
      = sumN K_dim (fun a => sumN K_dim (fun b => J a * Gram a b * J b))).
    {
      apply sumN_ext; intros a Ha.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros b Hb.
      ring.
    }
    rewrite Hdist.
    rewrite Houter_scale.
    field; lra.
Qed.
