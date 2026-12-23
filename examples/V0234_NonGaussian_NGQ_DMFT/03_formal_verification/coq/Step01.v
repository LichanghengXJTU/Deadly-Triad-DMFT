From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0234_ngq_step01_markov_trace_fgf :
  forall {Omega : Type} (E : NormExpectation Omega)
         (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4)
         (S_cnt : nat)
         (p_cur : nat -> R)
         (P_mu : nat -> nat -> R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur) /\
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0).
Proof.
  intros Omega E L N M D4 X_traj S_cnt p_cur P_mu Hmarkov.
  split.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hmarkov).
  - exact (eq40_fgf4_zero_source_normalization E L N M D4 X_traj).
Qed.
