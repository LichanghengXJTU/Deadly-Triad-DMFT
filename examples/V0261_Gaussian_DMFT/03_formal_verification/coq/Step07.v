From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0261_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3) (Phi : Mat) (cw_span : Vec),
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
    - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  (forall s : nat,
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN N (fun t => Phi t j * cw_span t))) =
    sumN N (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_span t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cw_span.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - intros s.
    unfold gram_from_Phi.
    assert (Hfactor :
      sumN N (fun j => Phi s j * (inv_sN * sumN N (fun t => Phi t j * cw_span t))) =
      inv_sN * sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * cw_span t))).
    { rewrite <- (sumN_scale_l N inv_sN
        (fun j => Phi s j * sumN N (fun t => Phi t j * cw_span t))).
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hfactor.
    replace (inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * cw_span t))))
      with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * cw_span t)))
      by ring.
    assert (Hinner :
      sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * cw_span t)) =
      sumN N (fun j => sumN N (fun t => Phi s j * (Phi t j * cw_span t)))).
    { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
    rewrite Hinner.
    rewrite sumN_comm.
    assert (Hswap :
      sumN N (fun t => sumN N (fun j => Phi s j * (Phi t j * cw_span t))) =
      sumN N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * cw_span t)).
    { apply sumN_ext. intros t Ht.
      transitivity (sumN N (fun j => (Phi s j * Phi t j) * cw_span t)).
      - apply sumN_ext. intros j Hj. ring.
      - apply sumN_scale_r. }
    rewrite Hswap.
    symmetry.
    rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
      (fun t => (sumN N (fun j => Phi s j * Phi t j)) * cw_span t)).
    apply sumN_ext. intros t Ht. ring.
Qed.
