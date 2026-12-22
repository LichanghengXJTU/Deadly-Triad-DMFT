From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0088_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (etaw etapi kc gamma rho Delta R_act sig_pi phi_b psi_b : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) +
           gamma * dot N w (phi s_next)))
    /\ (sqrt (INR B) * (etaw / (INR B * sqrt (INR N))) =
        etaw / (sqrt (INR B) * sqrt (INR N)))
    /\ ((etaw / (INR B * sqrt (INR N))) * (kc * rho * Delta * phi_b) =
        (etaw / INR B) * ((kc * rho * Delta * phi_b) / sqrt (INR N)))
    /\ ((etapi / (INR B * sqrt (INR M))) *
          (force_pi sig_pi rho Delta R_act * psi_b) =
        (etapi / INR B) *
          ((force_pi sig_pi rho Delta R_act * psi_b) / sqrt (INR M))).
Proof.
  intros N M B etaw etapi kc gamma rho Delta R_act sig_pi phi_b psi_b
         phi w w_R s s_next Y1 Y2 t1 t2 G HN HM HB Hsig.
  assert (HBN_nz : INR B <> 0) by lra.
  assert (HBNsN_nz : INR B * sqrt (INR N) <> 0).
  { apply Rgt_not_eq. apply Rmult_lt_0_compat.
    - lra.
    - apply sqrt_lt_R0. lra. }
  assert (HBMsM_nz : INR B * sqrt (INR M) <> 0).
  { apply Rgt_not_eq. apply Rmult_lt_0_compat.
    - lra.
    - apply sqrt_lt_R0. lra. }
  assert (HsN_nz : sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HsM_nz : sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (Hsig0 : sig_pi <> 0) by lra.
  assert (Hsig2_pos : 0 < sig_pi ^ 2).
  { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
    apply Rmult_lt_0_compat; exact Hsig. }
  assert (Hsig2_nz : sig_pi ^ 2 <> 0)
    by (apply Rgt_not_eq; exact Hsig2_pos).
  assert (Hsigprod_nz : sig_pi * sig_pi <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; exact Hsig).
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (sB := sqrt (INR B)) in *.
    assert (HsB_sq : sB * sB = INR B)
      by (unfold sB; apply sqrt_sqrt; lra).
    rewrite <- HsB_sq.
    assert (HsB_pos : 0 < sB) by (unfold sB; apply sqrt_lt_R0; lra).
    assert (HsB_nz : sB <> 0) by lra.
    assert (HsB2_nz : sB * sB <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat; lra).
    assert (HsB_sN_nz : sB * sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
          [lra | apply sqrt_lt_R0; lra]).
    assert (HsB2sN_nz : (sB * sB) * sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
          [apply Rmult_lt_0_compat; lra | apply sqrt_lt_R0; lra]).
    field; repeat split; try assumption; try lra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
