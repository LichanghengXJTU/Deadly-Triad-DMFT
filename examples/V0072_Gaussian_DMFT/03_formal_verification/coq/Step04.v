From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_v0072_bilin (N : nat) (K : Mat) (u v : Vec) : R :=
  dot N u (fun i => sumN N (fun j => K i j * v j)).

Definition Step04_v0072_comb3 (P : Param3) : Vec :=
  fun i => p_w P i + p_pi P i + p_mu P i.

Theorem v0072_step04_gaussian_bilinear_expansion :
  forall (D K_dim N : nat) (L_mat : Mat) (q : Vec) (P : Param3) (K : Mat),
    - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) * Step04_v0072_bilin N K (Step04_v0072_comb3 P) (Step04_v0072_comb3 P)
      = - (1 / 2) * sumN N (fun i => sumN N (fun j =>
          K i j * (p_w P i * p_w P j + p_pi P i * p_pi P j + p_mu P i * p_mu P j
                 + p_w P i * p_pi P j + p_pi P i * p_w P j
                 + p_w P i * p_mu P j + p_mu P i * p_w P j
                 + p_pi P i * p_mu P j + p_mu P i * p_pi P j))).
Proof.
  intros D K_dim N L_mat q P K.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold Step04_v0072_bilin, Step04_v0072_comb3, dot.
    assert (Hsum :
      sumN N (fun i => (p_w P i + p_pi P i + p_mu P i) *
        sumN N (fun j => K i j * (p_w P j + p_pi P j + p_mu P j)))
      = sumN N (fun i => sumN N (fun j =>
          K i j * (p_w P i * p_w P j + p_pi P i * p_pi P j + p_mu P i * p_mu P j
                 + p_w P i * p_pi P j + p_pi P i * p_w P j
                 + p_w P i * p_mu P j + p_mu P i * p_w P j
                 + p_pi P i * p_mu P j + p_mu P i * p_pi P j)))).
    {
      apply sumN_ext; intros i Hi.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros j Hj.
      ring.
    }
    rewrite Hsum.
    reflexivity.
Qed.
