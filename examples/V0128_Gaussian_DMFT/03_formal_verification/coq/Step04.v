From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0128_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (n : nat) (Kmat : Mat) (J : Vec),
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * dot n J (fun k => sumN n (fun l => Kmat k l * J l))
       = - (1 / 2) *
           sumN n (fun k => sumN n (fun l => Kmat k l * J k * J l))).
Proof.
  intros D K_dim L_mat q n Kmat J.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot.
    assert (Hsum :
      sumN n (fun k => J k * sumN n (fun l => Kmat k l * J l))
      = sumN n (fun k => sumN n (fun l => Kmat k l * J k * J l))).
    { apply sumN_ext.
      intros k Hk.
      rewrite <- (sumN_scale_l n (J k) (fun l => Kmat k l * J l)).
      apply sumN_ext.
      intros l Hl.
      ring. }
    rewrite Hsum.
    reflexivity.
Qed.
