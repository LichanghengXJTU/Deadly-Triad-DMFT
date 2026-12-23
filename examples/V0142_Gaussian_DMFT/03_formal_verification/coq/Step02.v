From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0142_step02_dirac_embedding_and_td_decomp :
  forall (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (B_r eta_w eta_pi eta_mu k_c k_a rho_w rho_pi Delta_w Delta_pi R_act phi_w psi_val sig_pi theta_pi theta_mu : R),
  0 < INR N ->
  0 < INR M ->
  0 < B_r ->
  sig_pi <> 0 ->
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
    / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  ((eta_w / (B_r * sqrt (INR N))) * (k_c * rho_w * Delta_w * phi_w) =
    eta_w * k_c * rho_w * Delta_w * phi_w / (B_r * sqrt (INR N))) /\
  ((eta_pi / (B_r * sqrt (INR M))) * (k_a * force_pi sig_pi rho_pi Delta_pi R_act * psi_val) =
    eta_pi * k_a * force_pi sig_pi rho_pi Delta_pi R_act * psi_val / (B_r * sqrt (INR M))) /\
  (eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu).
Proof.
  intros t1 t2 G N M gamma phi w w_R s s_next B_r eta_w eta_pi eta_mu k_c k_a rho_w rho_pi Delta_w Delta_pi R_act phi_w psi_val sig_pi theta_pi theta_mu HN HM HB Hsigpi.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination nat nat t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HBr : B_r <> 0) by lra.
    assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hden : B_r * sqrt (INR N) <> 0).
    { intro Hzero.
      apply Rmult_integral in Hzero.
      destruct Hzero as [H1 | H2]; [apply HBr; exact H1 | apply HsN; exact H2]. }
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold force_pi.
    assert (HBr : B_r <> 0) by lra.
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro Hzero.
      replace (sig_pi ^ 2) with (sig_pi * sig_pi) in Hzero by ring.
      apply Rmult_integral in Hzero.
      destruct Hzero as [H1 | H2]; contradiction. }
    assert (HBsM : B_r * sqrt (INR M) <> 0).
    { intro Hzero.
      apply Rmult_integral in Hzero.
      destruct Hzero as [H1 | H2]; [apply HBr; exact H1 | apply HsM; exact H2]. }
    assert (Hdenpi : (B_r * sqrt (INR M)) * sig_pi ^ 2 <> 0).
    { intro Hzero.
      apply Rmult_integral in Hzero.
      destruct Hzero as [H1 | H2]; [apply HBsM; exact H1 | apply Hsig2; exact H2]. }
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - ring.
Qed.
