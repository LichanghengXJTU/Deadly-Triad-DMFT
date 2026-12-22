From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (eta_w b_batch : R) (n_dim : nat) : R :=
  eta_w / (b_batch * sqrt (INR n_dim)).

Definition Step02_cpi (eta_pi b_batch : R) (m_dim : nat) : R :=
  eta_pi / (b_batch * sqrt (INR m_dim)).

Definition Step02_ceta (eta_f b_batch : R) (m_dim : nat) : R :=
  eta_f / (b_batch * sqrt (INR m_dim)).

Definition Step02_Fpi_from_c
    (c_pi rho del r_act sig_pi psi_val : R) : R :=
  c_pi * rho * del * r_act * psi_val / (sig_pi ^ 2).

Definition Step02_Fpi_direct
    (eta_pi b_batch : R) (m_dim : nat)
    (rho del r_act sig_pi psi_val : R) : R :=
  eta_pi * rho * del * r_act * psi_val /
  (b_batch * sqrt (INR m_dim) * sig_pi ^ 2)
.

Definition Step02_feta (m_dim : nat) (eta psi : Vec) : R :=
  1 + dot m_dim eta psi / sqrt (INR m_dim).

Definition Step02_Feta_from_c
    (c_eta rho ind gamma f_s f_sp psi_sp : R) : R :=
  c_eta * (ind + gamma * rho * f_s - f_sp) * psi_sp.

Definition Step02_Feta_direct
    (eta_f b_batch : R) (m_dim : nat)
    (rho ind gamma f_s f_sp psi_sp : R) : R :=
  eta_f * (ind + gamma * rho * f_s - f_sp) * psi_sp /
  (b_batch * sqrt (INR m_dim)).

Theorem v0103_step02_dirac_embedding_and_td_decomp :
  forall (n_dim m_dim : nat) (gamma : R) (phi : nat -> Vec)
         (chi : Param4) (w_R : Vec) (s s_next : nat)
         (G0 : nat -> nat -> R)
         (eta_w eta_pi eta_f b_batch rho del r_act sig_pi
          psi_pi_s psi_sp ind : R)
         (psi_s_vec psi_sp_vec : Vec),
    0 < INR n_dim ->
    0 < INR m_dim ->
    0 < b_batch ->
    0 < sig_pi ->
    (dirac_eval s (fun x : nat =>
       dirac_eval s_next (fun y : nat => G0 x y)) = G0 s s_next) /\
    (proj_V n_dim phi w_R s
       + gamma * proj_V n_dim phi (p4_w chi) s_next
       - proj_V n_dim phi (p4_w chi) s =
     / sqrt (INR n_dim) *
       (dot n_dim (fun j => w_R j - p4_w chi j) (phi s)
        + gamma * dot n_dim (p4_w chi) (phi s_next))) /\
    (Step02_cw eta_w b_batch n_dim * sqrt b_batch =
     eta_w / (sqrt b_batch * sqrt (INR n_dim))) /\
    (Step02_Fpi_from_c (Step02_cpi eta_pi b_batch m_dim)
       rho del r_act sig_pi psi_pi_s =
     Step02_Fpi_direct eta_pi b_batch m_dim
       rho del r_act sig_pi psi_pi_s) /\
    (Step02_Feta_from_c (Step02_ceta eta_f b_batch m_dim)
       rho ind gamma
       (Step02_feta m_dim (p4_aux chi) psi_s_vec)
       (Step02_feta m_dim (p4_aux chi) psi_sp_vec) psi_sp =
     Step02_Feta_direct eta_f b_batch m_dim
       rho ind gamma
       (Step02_feta m_dim (p4_aux chi) psi_s_vec)
       (Step02_feta m_dim (p4_aux chi) psi_sp_vec) psi_sp).
Proof.
  intros n_dim m_dim gamma phi chi w_R s s_next G0
         eta_w eta_pi eta_f b_batch rho del r_act sig_pi
         psi_pi_s psi_sp ind psi_s_vec psi_sp_vec
         HN HM HB Hsig.
  assert (HsN_pos : 0 < sqrt (INR n_dim))
    by (apply sqrt_lt_R0; lra).
  assert (HsM_pos : 0 < sqrt (INR m_dim))
    by (apply sqrt_lt_R0; lra).
  assert (Hsig2_pos : 0 < sig_pi ^ 2) by nra.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination s (fun _ : nat => s_next) G0).
  - exact (eq03_v0001_td_residual_decomp
             n_dim gamma phi (p4_w chi) w_R s s_next HN).
  - unfold Step02_cw.
    set (sb := sqrt b_batch).
    assert (Hsb_sq : sb * sb = b_batch)
      by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb)
      by (unfold sb; apply sqrt_lt_R0; lra).
    rewrite <- Hsb_sq.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq;
           repeat apply Rmult_lt_0_compat;
           try assumption; try nra; try lra).
  - unfold Step02_Fpi_from_c, Step02_Fpi_direct, Step02_cpi.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq;
           repeat apply Rmult_lt_0_compat;
           try assumption; try nra; try lra).
  - set (f_s := Step02_feta m_dim (p4_aux chi) psi_s_vec).
    set (f_sp := Step02_feta m_dim (p4_aux chi) psi_sp_vec).
    unfold Step02_Feta_from_c, Step02_Feta_direct, Step02_ceta.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq;
           repeat apply Rmult_lt_0_compat;
           try assumption; try nra; try lra).
Qed.
