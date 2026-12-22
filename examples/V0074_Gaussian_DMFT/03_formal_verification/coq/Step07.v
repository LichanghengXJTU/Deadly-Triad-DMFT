From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0074_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (inv_N : R) (Phi : Mat) (c_span : Vec) (s_span : nat),
    (S_collective_pair B_r
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
       - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) /\
    (sumN N (fun j => Phi s_span j * (inv_N * sumN N (fun t => Phi t j * c_span t))) =
       sumN N (fun t => gram_from_Phi N inv_N Phi s_span t * c_span t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat inv_N Phi c_span s_span.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq16.
  cbv zeta in Heq16.
  destruct Heq16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - unfold gram_from_Phi.
    transitivity (sumN N (fun j => sumN N (fun t => Phi s_span j * (inv_N * (Phi t j * c_span t))))).
    + apply sumN_ext; intros j Hj.
      rewrite <- sumN_scale_l.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros t Ht.
      ring.
    + rewrite sumN_comm.
      apply sumN_ext; intros t Ht.
      transitivity (sumN N (fun j => (inv_N * (Phi s_span j * Phi t j)) * c_span t)).
      * apply sumN_ext; intros j Hj.
        ring.
      * rewrite sumN_scale_r.
        rewrite sumN_scale_l.
        ring.
Qed.
