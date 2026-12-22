From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_c_w (eta_w : R) (B N : nat) : R :=
  (eta_w / INR B) / sqrt (INR N).

Definition step02_c_pi (eta_pi : R) (B M : nat) : R :=
  (eta_pi / INR B) / sqrt (INR M).

Definition step02_c_eta (eta_eta : R) (B M : nat) : R :=
  (eta_eta / INR B) / sqrt (INR M).

Definition step02_f_eta (M : nat) (eta_vec psi_vec : Vec) : R :=
  1 + dot M eta_vec psi_vec / sqrt (INR M).

Definition step02_m_proj (M : nat) (theta psi_vec : Vec) : R :=
  dot M theta psi_vec / sqrt (INR M).

Definition step02_F_w (k_c rho delta_val phi_val : R) : R :=
  k_c * rho * delta_val * phi_val.

Definition step02_F_piA (k_a rho delta_val R_act psi_val sig_pi2 : R) : R :=
  k_a * rho * delta_val * R_act * psi_val / sig_pi2.

Definition step02_F_piB (k_a rho delta_val R_act psi_val sig_pi2 : R) : R :=
  k_a * rho * delta_val * psi_val * R_act * (1 / sig_pi2).

Definition step02_F_eta (i_step gamma rho f_eta f_eta_next : R) : R :=
  i_step + gamma * rho * f_eta - f_eta_next.

Definition step02_force_residual
  (N M B : nat)
  (gamma rho delta_val R_act i_step sig_pi phi_val psi_force
   eta_w_lr eta_pi_lr eta_eta_lr f_eta f_eta_next : R) : R :=
  step02_c_w eta_w_lr B N *
    step02_F_w f_eta rho delta_val phi_val
  - (sqrt (INR B) * step02_c_w eta_w_lr B N) *
      step02_F_w f_eta rho delta_val phi_val / sqrt (INR B)
  + step02_c_pi eta_pi_lr B M *
      step02_F_piA f_eta rho delta_val R_act psi_force (sig_pi * sig_pi)
  - step02_c_pi eta_pi_lr B M *
      step02_F_piB f_eta rho delta_val R_act psi_force (sig_pi * sig_pi)
  + step02_c_eta eta_eta_lr B M *
      step02_F_eta i_step gamma rho f_eta f_eta_next * psi_force
  - step02_c_eta eta_eta_lr B M *
      (i_step - f_eta_next + gamma * rho * f_eta) * psi_force
  + sqrt (INR B) * step02_c_w eta_w_lr B N
  - sqrt (INR B) * step02_c_w eta_w_lr B N.

Theorem v0041_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (P : Param4) (psi_s psi_next : Vec)
         (b_mu tau_batch rho delta_val i_step sig_pi
          phi_s psi_force eta_w_lr eta_pi_lr eta_eta_lr : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    (dirac_eval s
       (fun y1 =>
          dirac_eval (proj_V N phi (p4_w P) y1) (fun y2 => y2))
       = proj_V N phi (p4_w P) s) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (step02_force_residual N M B gamma rho delta_val
       (b_mu + step02_m_proj M (p4_mu P) psi_s + tau_batch
          - step02_m_proj M (p4_pi P) psi_s)
       i_step sig_pi phi_s psi_force
       eta_w_lr eta_pi_lr eta_eta_lr
       (step02_f_eta M (p4_aux P) psi_s)
       (step02_f_eta M (p4_aux P) psi_next) = 0).
Proof.
  intros N M B gamma phi w w_R s s_next P psi_s psi_next
         b_mu tau_batch rho delta_val i_step sig_pi phi_s psi_force
         eta_w_lr eta_pi_lr eta_eta_lr HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination s
             (proj_V N phi (p4_w P)) (fun _ y2 => y2)).
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - unfold step02_force_residual, step02_c_w, step02_c_pi,
      step02_c_eta, step02_F_w, step02_F_piA, step02_F_piB,
      step02_F_eta.
    assert (HposSN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HposSM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    assert (HposSB : 0 < sqrt (INR B)) by (apply sqrt_lt_R0; lra).
    assert (HposB : 0 < INR B) by lra.
    assert (HposSIG : 0 < sig_pi) by lra.
    field; repeat match goal with
                  | |- _ /\ _ => split
                  end;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (symmetry; apply Rgt_not_eq; nra);
      try (intro Hx; nra).
Qed.
