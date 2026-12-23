From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0133_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (Gfun : Y1 -> Y2 -> R)
         (N M Bnat : nat) (gamma eta_w eta_pi sig_pi : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (rho delta_f phi_val ract : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bnat ->
    0 < sig_pi ->
    (dirac_eval t1
       (fun y1 => dirac_eval (t2 y1) (fun y2 => Gfun y1 y2)) =
       Gfun t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    ((eta_w / (INR Bnat * sqrt (INR N))) *
       (1 * sumN Bnat (fun b => rho b * delta_f b * phi_val b)) +
     (eta_pi / (INR Bnat * sqrt (INR M))) *
       (1 * sumN Bnat (fun b => force_pi sig_pi (rho b) (delta_f b) (ract b)))
     =
     (sqrt (INR Bnat) * (eta_w / (INR Bnat * sqrt (INR N)))) *
       ((1 / sqrt (INR Bnat)) *
        sumN Bnat (fun b => rho b * delta_f b * phi_val b)) +
     (sqrt (INR Bnat) * (eta_pi / (INR Bnat * sqrt (INR M)))) *
       ((1 / sqrt (INR Bnat)) *
        sumN Bnat (fun b => force_pi sig_pi (rho b) (delta_f b) (ract b)))).
Proof.
  intros Y1 Y2 t1 t2 Gfun N M Bnat gamma eta_w eta_pi sig_pi
         phi w w_R s s_next rho delta_f phi_val ract
         HN HM HB Hs.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - assert (HBnz : INR Bnat <> 0) by (apply Rgt_not_eq; exact HB).
    assert (Hsnz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hs).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
    assert (HsBN : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
    assert (HsBM : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
    assert (HsBB : sqrt (INR Bnat) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HB).
    assert (HprodBN : INR Bnat * sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
          [exact HB | apply sqrt_lt_R0; exact HN]).
    assert (HprodBM : INR Bnat * sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
          [exact HB | apply sqrt_lt_R0; exact HM]).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           [lra | apply sqrt_lt_R0; lra]);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
