From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0107_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma Bbatch sig_pi eta_w eta_pi eta_f rho kc ka Delta R_act
          i_term f_s f_sp phi_val psi_val psi_prime_val : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (sqrt Bbatch * (eta_w / (Bbatch * sqrt (INR N))) =
       eta_w / (sqrt Bbatch * sqrt (INR N))) /\
    ((eta_w / (Bbatch * sqrt (INR N))) * (rho * kc * Delta * phi_val) =
       eta_w * rho * kc * Delta * phi_val / (Bbatch * sqrt (INR N))) /\
    ((eta_pi / (Bbatch * sqrt (INR M))) *
         (rho * ka * Delta * R_act * psi_val / sig_pi ^ 2) =
       eta_pi * rho * ka * Delta * R_act * psi_val /
         (Bbatch * sqrt (INR M) * sig_pi ^ 2)) /\
    ((eta_f / (Bbatch * sqrt (INR M))) *
         ((i_term + gamma * rho * f_s - f_sp) * psi_prime_val) =
       eta_f * (i_term + gamma * rho * f_s - f_sp) * psi_prime_val /
         (Bbatch * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma Bbatch sig_pi eta_w eta_pi eta_f rho kc ka
         Delta R_act i_term f_s f_sp phi_val psi_val psi_prime_val
         phi w w_R s s_next HN HM HB Hsig.
  assert (HB_nz : Bbatch <> 0) by (intro H; lra).
  assert (HsB_nz : sqrt Bbatch <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HB).
  assert (HsN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
  assert (HsM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
  assert (Hsig_nz : sig_pi <> 0) by (intro H; lra).
  assert (Hsig2_nz : sig_pi ^ 2 <> 0).
  { intro H.
    apply Rmult_integral in H.
    destruct H as [H0 | H0]; lra. }
  assert (HBsN_nz : Bbatch * sqrt (INR N) <> 0).
  { intro H.
    apply Rmult_integral in H.
    destruct H as [H0 | H0]; [exact (HB_nz H0) | exact (HsN_nz H0)]. }
  assert (HBsM_nz : Bbatch * sqrt (INR M) <> 0).
  { intro H.
    apply Rmult_integral in H.
    destruct H as [H0 | H0]; [exact (HB_nz H0) | exact (HsM_nz H0)]. }
  assert (HBsM_sig2_nz : Bbatch * sqrt (INR M) * sig_pi ^ 2 <> 0).
  { intro H.
    apply Rmult_integral in H.
    destruct H as [H0 | H0]; [exact (HBsM_nz H0) | exact (Hsig2_nz H0)]. }
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (sb := sqrt Bbatch).
    assert (Hsb_nz : sb <> 0).
    { unfold sb; apply Rgt_not_eq, sqrt_lt_R0; exact HB. }
    assert (Hsb_sN_nz : sb * sqrt (INR N) <> 0).
    { intro H.
      apply Rmult_integral in H.
      destruct H as [H0 | H0]; [exact (Hsb_nz H0) | exact (HsN_nz H0)]. }
    assert (Hsb2_sN_nz : (sb * sb) * sqrt (INR N) <> 0).
    { intro H.
      apply Rmult_integral in H.
      destruct H as [H0 | H0].
      - apply Rmult_integral in H0.
        destruct H0 as [H00 | H00]; [exact (Hsb_nz H00) | exact (Hsb_nz H00)].
      - exact (HsN_nz H0). }
    assert (HB_sq : sb * sb = Bbatch).
    { unfold sb; apply Rsqr_sqrt; lra. }
    rewrite <- HB_sq.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
