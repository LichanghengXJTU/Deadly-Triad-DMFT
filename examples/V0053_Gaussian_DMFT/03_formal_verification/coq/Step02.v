From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0053_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
    (g_fun : Y1 -> Y2 -> R)
    (n_dim m_dim b_batch : nat)
    (gamma eta_w eta_pi eta_mu fstar k0 rho delta_val r_act sig_pi : R)
    (phi psi : nat -> Vec) (w w_r : Vec) (s s_next : nat),
    0 < INR n_dim ->
    0 < INR m_dim ->
    0 < INR b_batch ->
    0 < sig_pi ->
    eta_mu = 0 ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => g_fun y1 y2)) =
      g_fun t1 (t2 t1) /\
    (proj_V n_dim phi w_r s + gamma * proj_V n_dim phi w s_next - proj_V n_dim phi w s =
      / sqrt (INR n_dim) *
        (dot n_dim (fun j => w_r j - w j) (phi s) +
         gamma * dot n_dim w (phi s_next))) /\
    (forall j : nat,
      (eta_w / (INR b_batch * sqrt (INR n_dim))) *
        (fstar * rho * delta_val * phi s j) =
      (eta_w * fstar * rho * delta_val * phi s j) /
        (INR b_batch * sqrt (INR n_dim))) /\
    (forall j : nat,
      (eta_pi / (INR b_batch * sqrt (INR m_dim))) *
        (k0 * force_pi sig_pi rho delta_val r_act * psi s j) =
      (eta_pi * k0 * rho * delta_val * r_act * psi s j) /
        (INR b_batch * sqrt (INR m_dim) * sig_pi ^ 2)) /\
    (eta_mu / (INR b_batch * sqrt (INR m_dim)) = 0).
Proof.
  intros Y1 Y2 t1 t2 g_fun n_dim m_dim b_batch
         gamma eta_w eta_pi eta_mu fstar k0 rho delta_val r_act sig_pi
         phi psi w w_r s s_next Hn Hm Hb Hsig Hmu.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 g_fun).
  - exact (eq03_v0001_td_residual_decomp n_dim gamma phi w w_r s s_next Hn).
  - intros j. unfold Rdiv. ring.
  - intros j. unfold force_pi.
    assert (Hbm_pos : 0 < INR b_batch * sqrt (INR m_dim)).
    { apply Rmult_lt_0_compat.
      - lra.
      - apply sqrt_lt_R0. exact Hm. }
    assert (Hsig2_pos : 0 < sig_pi ^ 2).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      apply Rmult_lt_0_compat; lra. }
    assert (Hbnz : INR b_batch <> 0).
    { apply Rgt_not_eq. exact Hb. }
    assert (Hsqrtm_nz : sqrt (INR m_dim) <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact Hm. }
    assert (Hbm_nz : INR b_batch * sqrt (INR m_dim) <> 0).
    { apply Rgt_not_eq. exact Hbm_pos. }
    assert (Hsig_nz : sig_pi <> 0).
    { apply Rgt_not_eq. exact Hsig. }
    assert (Hsig2_nz : sig_pi ^ 2 <> 0).
    { apply Rgt_not_eq. exact Hsig2_pos. }
    assert (Hden_nz : INR b_batch * sqrt (INR m_dim) * sig_pi ^ 2 <> 0).
    { apply Rgt_not_eq.
      apply Rmult_lt_0_compat.
      - exact Hbm_pos.
      - exact Hsig2_pos. }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - unfold Rdiv. rewrite Hmu. ring.
Qed.
