From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0021_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (M : nat) (B_batch eta_w eta_pi eta_f sig_pi rho Delta R_act phis_val : R)
         (feta fetanp snext_val psi_next_val : R)
         (H_N : 0 < INR N) (H_M : 0 < INR M)
         (H_B : B_batch <> 0) (H_sig : sig_pi <> 0),
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((eta_w / (B_batch * sqrt (INR N))) * (rho * Delta * phis_val) =
      (eta_w / B_batch) * rho * Delta * phis_val / sqrt (INR N)) /\
    ((eta_pi / (B_batch * sqrt (INR M))) *
        (feta * force_pi sig_pi rho Delta R_act) =
      (eta_pi / B_batch) * feta * force_pi sig_pi rho Delta R_act / sqrt (INR M)) /\
    ((eta_f / (B_batch * sqrt (INR M))) *
        (snext_val + gamma * rho * feta - fetanp) * psi_next_val =
      (eta_f / B_batch) * (snext_val + gamma * rho * feta - fetanp) *
        psi_next_val / sqrt (INR M)).
Proof.
  intros.
  assert (HsqrtN : sqrt (INR N) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. exact H_N. }
  assert (HsqrtM : sqrt (INR M) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. exact H_M. }
  assert (H_BN : B_batch * sqrt (INR N) <> 0).
  { intro Hprod.
    destruct (Rmult_integral B_batch (sqrt (INR N)) Hprod) as [HB0 | Hs0].
    - exact (H_B HB0).
    - exact (HsqrtN Hs0). }
  assert (H_BM : B_batch * sqrt (INR M) <> 0).
  { intro Hprod.
    destruct (Rmult_integral B_batch (sqrt (INR M)) Hprod) as [HB0 | Hs0].
    - exact (H_B HB0).
    - exact (HsqrtM Hs0). }
  assert (H_sig2 : sig_pi ^ 2 <> 0).
  { intro Hsq.
    apply H_sig.
    replace (sig_pi ^ 2) with (sig_pi * sig_pi) in Hsq by ring.
    destruct (Rmult_integral sig_pi sig_pi Hsq) as [Hs0 | Hs0]; exact Hs0. }
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp.
    exact H_N.
  - field; repeat split; try assumption; try lra; try nra.
  - unfold force_pi.
    field; repeat split; try assumption; try lra; try nra.
  - field; repeat split; try assumption; try lra; try nra.
Qed.
