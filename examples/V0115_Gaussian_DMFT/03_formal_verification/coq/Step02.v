From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0115_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi kc ka rho delta_r phi_val R_act sig_pi : R)
         (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR B)
         (Hsig : 0 < sig_pi),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  ((eta_w / (INR B * sqrt (INR N))) * (kc * rho * delta_r * phi_val) +
   (eta_pi / (INR B * sqrt (INR M))) * (ka * force_pi sig_pi rho delta_r R_act) =
   ((sqrt (INR B) * (eta_w / (INR B * sqrt (INR N)))) / sqrt (INR B)) *
     (kc * rho * delta_r * phi_val) +
   ((sqrt (INR B) * (eta_pi / (INR B * sqrt (INR M)))) / sqrt (INR B)) *
     (ka * force_pi sig_pi rho delta_r R_act)).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma phi w w_R s s_next
         eta_w eta_pi kc ka rho delta_r phi_val R_act sig_pi
         HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (Fw := kc * rho * delta_r * phi_val).
    set (Fpi := ka * force_pi sig_pi rho delta_r R_act).
    assert (HBnz : INR B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (Hsnz : sqrt (INR N) <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HN. }
    assert (Hsmz : sqrt (INR M) <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HM. }
    assert (Hsbz : sqrt (INR B) <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HB. }
    assert (HdenN : INR B * sqrt (INR N) <> 0).
    { intro H0.
      destruct (Rmult_integral (INR B) (sqrt (INR N)) H0) as [H1 | H1].
      - exact (HBnz H1).
      - exact (Hsnz H1). }
    assert (HdenM : INR B * sqrt (INR M) <> 0).
    { intro H0.
      destruct (Rmult_integral (INR B) (sqrt (INR M)) H0) as [H1 | H1].
      - exact (HBnz H1).
      - exact (Hsmz H1). }
    assert (Hsig_sq_nz : sig_pi ^ 2 <> 0) by (intro H0; nra).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
