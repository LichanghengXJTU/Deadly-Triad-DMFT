From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0232_ngq_step01_markov_trace_fgf :
  forall (S_cnt L N M : nat)
         (p_cur : nat -> R)
         (P_mu : nat -> nat -> R)
         (Omega : Type)
         (E : NormExpectation Omega)
         (X_traj : Omega -> nat -> Param3),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur /\
    FGF_Z E L N M X_traj zero_sources = mkC 1 0.
Proof.
  intros S_cnt L N M p_cur P_mu Omega E X_traj H_stochastic.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu H_stochastic).
  - apply eq05_fgf_zero_source_normalization.
Qed.
