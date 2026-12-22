From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0002_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (HN : 0 < INR N)
         (Bbatch Nsqrt Msqrt etaw etap sigpi rho Delta R_act kzero psi phi_s : R)
         (HB : Bbatch <> 0)
         (HB_N : Bbatch * Nsqrt <> 0)
         (HNnz : Nsqrt <> 0)
         (HB_M : Bbatch * Msqrt <> 0)
         (HMnz : Msqrt <> 0)
         (Hsig : sigpi <> 0)
         (Hsig2 : sigpi ^ 2 <> 0),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
     = G t1 (t2 t1)) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
     = / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s)
        + gamma * dot N w (phi s_next))) /\
  (Bbatch * (etaw / (Bbatch * Nsqrt)) = etaw / Nsqrt) /\
  (Bbatch * (etap / (Bbatch * Msqrt)) = etap / Msqrt) /\
  (Bbatch * (etaw / (Bbatch * Nsqrt)) * (rho * Delta * phi_s)
     = (etaw / Nsqrt) * (rho * Delta * phi_s)) /\
  (Bbatch * (etap / (Bbatch * Msqrt)) *
     (kzero * rho * Delta * (R_act / (sigpi ^ 2)) * psi)
     = (etap / Msqrt) *
       (kzero * rho * Delta * (R_act / (sigpi ^ 2)) * psi)).
Proof.
  intros.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try assumption; try lra; try nra.
  - field; repeat split; try assumption; try lra; try nra.
  - field; repeat split; try assumption; try lra; try nra.
  - field; repeat split; try assumption; try lra; try nra.
Qed.
