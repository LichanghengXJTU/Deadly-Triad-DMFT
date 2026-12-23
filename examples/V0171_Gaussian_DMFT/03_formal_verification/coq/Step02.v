From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0171_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR B)
         (gamma phis psis psisp : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_eta kc ka rho Delta R_act sig_pi ion f_eta f_etasp : R)
         (Hsig : 0 < sig_pi),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
     = G t1 (t2 t1)) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
     = / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
  ((eta_w / (INR B * sqrt (INR N))) * kc * rho * Delta * phis +
   (eta_pi / (INR B * sqrt (INR M))) * ka * force_pi sig_pi rho Delta R_act * psis +
   (eta_eta / (INR B * sqrt (INR M))) *
     (ion + gamma * rho * f_eta - f_etasp) * psisp
     =
   (eta_w / (INR B * sqrt (INR N))) * kc * rho * Delta * phis +
   (eta_pi / (INR B * sqrt (INR M) * sig_pi ^ 2)) *
     ka * rho * Delta * R_act * psis +
   (eta_eta / (INR B * sqrt (INR M))) *
     (ion * psisp + gamma * rho * f_eta * psisp - f_etasp * psisp)).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    assert (HsN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
    assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    field; repeat split; try assumption; try lra;
      try (apply Rgt_not_eq; nra); try nra.
Qed.
