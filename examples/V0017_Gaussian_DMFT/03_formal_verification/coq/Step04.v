From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0017_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat Kmat : Mat) (q J : Vec),
    (- (1 / 2) * sumN K_dim
          (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (- (1 / 2) * dot K_dim J (fun k => sumN K_dim (fun l => Kmat k l * J l))
       = - (1 / 2) * sumN K_dim
             (fun k => sumN K_dim (fun l => J k * Kmat k l * J l))).
Proof.
  intros D K_dim L_mat Kmat q J.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold dot.
    assert (Hbil :
      sumN K_dim (fun k => J k * sumN K_dim (fun l => Kmat k l * J l))
      = sumN K_dim (fun k => sumN K_dim (fun l => J k * Kmat k l * J l))).
    { apply sumN_ext. intros k Hk.
      rewrite <- sumN_scale_l.
      apply sumN_ext. intros l Hl.
      ring. }
    rewrite Hbil.
    reflexivity.
Qed.
