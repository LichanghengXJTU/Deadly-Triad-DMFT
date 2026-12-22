From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0108_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma eta_w eta_pi sig_pi Bscale rho Delta Ract phis : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < Bscale ->
    0 < sig_pi ->
    dirac_eval s (fun y1 : nat =>
      dirac_eval s_next (fun y2 : nat => G y1 y2)) = G s s_next
    /\
    proj_V N phi w_R s + gamma * proj_V N phi w s_next
      - proj_V N phi w s =
      / sqrt (INR N) *
      (dot N (fun j => w_R j - w j) (phi s) +
       gamma * dot N w (phi s_next))
    /\
    (eta_w / (Bscale * sqrt (INR N))) * (rho * Delta * phis) =
    eta_w * rho * Delta * phis / (Bscale * sqrt (INR N))
    /\
    (eta_pi / (Bscale * sqrt (INR M))) *
      (force_pi sig_pi rho Delta Ract) =
    eta_pi * rho * Delta * Ract /
      (Bscale * sqrt (INR M) * sig_pi ^ 2).
Proof.
  intros N M gamma eta_w eta_pi sig_pi Bscale rho Delta Ract phis
         phi w w_R s s_next G HN HM HB Hsig.
  assert (HNsqrt_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
  assert (HMsqrt_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
  assert (HB_nz : Bscale <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HNsqrt_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HNsqrt_pos).
  assert (HMsqrt_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HMsqrt_pos).
  assert (HDw_pos : 0 < Bscale * sqrt (INR N)) by (apply Rmult_lt_0_compat; [exact HB | exact HNsqrt_pos]).
  assert (HDw : Bscale * sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HDw_pos).
  assert (HDpi_pos : 0 < Bscale * sqrt (INR M)) by (apply Rmult_lt_0_compat; [exact HB | exact HMsqrt_pos]).
  assert (HDpi : Bscale * sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HDpi_pos).
  assert (Hsig_nz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
  assert (Hsig2_pos : 0 < sig_pi ^ 2) by (simpl; nra).
  assert (Hsig2nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsig2_pos).
  assert (HDpi_prod_pos : 0 < Bscale * sqrt (INR M) * sig_pi ^ 2)
    by (apply Rmult_lt_0_compat; [exact HDpi_pos | exact Hsig2_pos]).
  assert (HDpi_prod : Bscale * sqrt (INR M) * sig_pi ^ 2 <> 0)
    by (apply Rgt_not_eq; exact HDpi_prod_pos).
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination s (fun _ : nat => s_next) G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; assumption.
  - unfold force_pi. field; repeat split; assumption.
Qed.
