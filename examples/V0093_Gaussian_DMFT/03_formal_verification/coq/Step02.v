From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0093_step02_dirac_embedding_and_td_decomp :
  forall (N M Q : nat)
         (gamma eta_w eta_pi eta_mu sig_pi B_r : R)
         (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (G : nat -> nat -> R)
         (rho_b Delta_b R_act psi_s F_w : R)
         (w_force pi_force mu_force : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    eta_mu = 0 ->
    (
      (dirac_eval s (fun x : nat => dirac_eval s_next (fun y : nat => G x y)) = G s s_next)
      /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
          / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
      /\ (sqrt B_r * (sqrt B_r * (eta_w / (B_r * sqrt (INR N)))) * F_w =
          eta_w * F_w / sqrt (INR N))
      /\ (B_r * (eta_pi / (B_r * sqrt (INR M))) * (force_pi sig_pi rho_b Delta_b R_act * psi_s) =
          eta_pi * rho_b * Delta_b * R_act * psi_s / (sqrt (INR M) * sig_pi ^ 2))
      /\ (eta_mu / (B_r * sqrt (INR M)) = 0)
      /\ (sumN Q (fun b : nat =>
                (eta_w / (B_r * sqrt (INR N))) * w_force b
                + (eta_pi / (B_r * sqrt (INR M))) * pi_force b
                + (eta_mu / (B_r * sqrt (INR M))) * mu_force b) =
          (eta_w / (B_r * sqrt (INR N))) * sumN Q w_force
          + (eta_pi / (B_r * sqrt (INR M))) * sumN Q pi_force
          + (eta_mu / (B_r * sqrt (INR M))) * sumN Q mu_force)
    ).
Proof.
  intros N M Q gamma eta_w eta_pi eta_mu sig_pi B_r phi w w_R s s_next G
         rho_b Delta_b R_act psi_s F_w w_force pi_force mu_force
         HN HM HB Hsig He_mu.
  assert (HsqrtN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
  assert (HsqrtM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
  assert (HsqrtN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsqrtN_pos).
  assert (HsqrtM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsqrtM_pos).
  assert (HBz : B_r <> 0) by lra.
  assert (Hsig_nz : sig_pi <> 0) by lra.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination nat nat s (fun _ : nat => s_next) G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsqrtB_sq : sqrt B_r * sqrt B_r = B_r) by (apply sqrt_sqrt; lra).
    assert (HsqrtB_pos : 0 < sqrt B_r) by (apply sqrt_lt_R0; lra).
    assert (HsqrtB_nz : sqrt B_r <> 0) by (apply Rgt_not_eq; exact HsqrtB_pos).
    set (sb := sqrt B_r) in *.
    symmetry in HsqrtB_sq.
    rewrite HsqrtB_sq.
    assert (Hsb_sq_nz : sb * sb <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0]; exact (HsqrtB_nz H0). }
    assert (Hden3_nz : (sb * sb) * sqrt (INR N) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0].
      - exact (Hsb_sq_nz H0).
      - exact (HsqrtN_nz H0). }
    field; repeat split; first [assumption | apply Rgt_not_eq; nra].
  - unfold force_pi.
    replace (sig_pi ^ 2) with (sig_pi * sig_pi) by (simpl; ring).
    assert (Hsig_sq_nz : sig_pi * sig_pi <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0]; exact (Hsig_nz H0). }
    assert (H_Br_sqrtM_nz : B_r * sqrt (INR M) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0].
      - exact (HBz H0).
      - exact (HsqrtM_nz H0). }
    assert (H_sqrtM_sq_nz : sqrt (INR M) * (sig_pi * sig_pi) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0].
      - exact (HsqrtM_nz H0).
      - exact (Hsig_sq_nz H0). }
    assert (Hden4_left : B_r * sqrt (INR M) * (sig_pi * sig_pi) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0].
      - exact (H_Br_sqrtM_nz H0).
      - exact (Hsig_sq_nz H0). }
    assert (Hden4_right : sqrt (INR M) * (sig_pi * sig_pi) <> 0).
    { exact H_sqrtM_sq_nz. }
    field; repeat split; first [assumption | apply Rgt_not_eq; nra].
  - rewrite He_mu.
    unfold Rdiv.
    rewrite Rmult_0_l.
    reflexivity.
  - repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    reflexivity.
Qed.
