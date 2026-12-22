From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0050_ngq_step01_markov_trace_fgf :
  forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
    (X_traj : Omega -> nat -> Param3)
    (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 /\
     sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) = 1).
Proof.
  intros Omega E L N M X_traj S_cnt p_cur P_mu Hrow Hsum.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq05_fgf_zero_source_normalization Omega E L N M X_traj).
  - assert (Hmass := v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hrow).
    rewrite Hmass, Hsum. reflexivity.
  - assert (Hthird :
      sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp))
      = sumN S_cnt p_cur).
    { apply sumN_ext. intros s Hs. rewrite (Hrow s Hs); ring. }
    rewrite Hthird, Hsum. reflexivity.
Qed.
