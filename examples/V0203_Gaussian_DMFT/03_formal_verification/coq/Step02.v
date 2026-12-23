From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0203_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat)
         (phi psi : nat -> Vec)
         (w w_R : Vec) (P : Param3) (s s_next : nat)
         (gamma eta_w eta_pi kc_val k_a sigma_pi sigma_mu rho Delta_val tau_val xi_val b_pi b_mu : R)
         (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR Bbatch)
         (Hsigma_pi : 0 < sigma_pi),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  (b_mu - b_pi + dot M (fun j => p_mu P j - p_pi P j) (psi s) / sqrt (INR M) =
     b_mu - b_pi + (dot M (p_mu P) (psi s) - dot M (p_pi P) (psi s)) / sqrt (INR M)) /\
  (eta_w / (INR Bbatch * sqrt (INR N)) *
      (kc_val * rho * Delta_val * dot N (p_w P) (phi s)) =
   eta_w * kc_val * rho * Delta_val * dot N (p_w P) (phi s) /
      (INR Bbatch * sqrt (INR N))) /\
  (eta_pi / (INR Bbatch * sqrt (INR M)) *
      (k_a * force_pi sigma_pi rho Delta_val (tau_val + sigma_mu * xi_val) *
         dot M (p_pi P) (psi s)) =
   eta_pi * k_a * force_pi sigma_pi rho Delta_val (tau_val + sigma_mu * xi_val) *
      dot M (p_pi P) (psi s) / (INR Bbatch * sqrt (INR M))) /\
  (eta_w / (sqrt (INR Bbatch) * sqrt (INR N)) =
     sqrt (INR Bbatch) * (eta_w / (INR Bbatch * sqrt (INR N)))).
Proof.
  intros Y1 Y2 t1 t2 G N M Bbatch phi psi w w_R P s s_next
         gamma eta_w eta_pi kc_val k_a sigma_pi sigma_mu rho Delta_val tau_val xi_val b_pi b_mu
         HN HM HB Hsigma_pi.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hdot : dot M (fun j => p_mu P j - p_pi P j) (psi s) =
                   dot M (p_mu P) (psi s) - dot M (p_pi P) (psi s)).
    { unfold dot.
      rewrite <- (sumN_minus M (fun j => p_mu P j * psi s j)
                                (fun j => p_pi P j * psi s j)).
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hdot. reflexivity.
  - assert (HN_sqrt_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HprodN_pos : 0 < INR Bbatch * sqrt (INR N))
      by (apply Rmult_lt_0_compat; [lra | exact HN_sqrt_pos]).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; assumption);
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; assumption);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (HM_sqrt_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    assert (HprodM_pos : 0 < INR Bbatch * sqrt (INR M))
      by (apply Rmult_lt_0_compat; [lra | exact HM_sqrt_pos]).
    assert (Hsigpi_mul_pos : 0 < sigma_pi * sigma_pi)
      by (apply Rmult_lt_0_compat; lra).
    assert (Hsigpi_nz : sigma_pi <> 0)
      by (apply Rgt_not_eq; exact Hsigma_pi).
    assert (Hsigpi_mul_nz : sigma_pi * sigma_pi <> 0)
      by (apply Rgt_not_eq; exact Hsigpi_mul_pos).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; assumption);
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; assumption);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - set (sb := sqrt (INR Bbatch)).
    assert (Hsb2 : sb * sb = INR Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    assert (HN_sqrt_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsb_nz : sb <> 0) by (apply Rgt_not_eq; exact Hsb_pos).
    assert (Hk1_pos : 0 < sb * sqrt (INR N))
      by (apply Rmult_lt_0_compat; assumption).
    assert (Hsb_sq_pos : 0 < sb * sb)
      by (apply Rmult_lt_0_compat; assumption).
    assert (Hk2_pos : 0 < (sb * sb) * sqrt (INR N))
      by (apply Rmult_lt_0_compat; assumption).
    rewrite <- Hsb2.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; assumption);
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; assumption);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
