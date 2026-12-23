From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0224_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\
    inv_sN * sumN N (fun j =>
      Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    =
    sumN Sdim (fun t =>
      gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi c s.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
      yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [Htraj [Hpair HAC]].
    exact Hpair.
  - unfold gram_from_Phi.
    assert (Hfactor :
      sumN N (fun j =>
        Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
      = inv_sN * sumN N (fun j =>
        Phi s j * sumN Sdim (fun t => Phi t j * c t))).
    { rewrite <- sumN_scale_l.
      apply sumN_ext; intros j Hj; ring. }
    rewrite Hfactor.
    assert (Hcomm :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
      = sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
    { transitivity (sumN N (fun j =>
        sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
      - apply sumN_ext; intros j Hj.
        rewrite <- sumN_scale_l.
        apply sumN_ext; intros t Ht; ring.
      - apply sumN_comm. }
    rewrite Hcomm.
    assert (Hfactor2 :
      inv_sN * (inv_sN * sumN Sdim (fun t =>
        sumN N (fun j => Phi s j * (Phi t j * c t))))
      = (inv_sN * inv_sN) * sumN Sdim (fun t =>
        sumN N (fun j => Phi s j * (Phi t j * c t)))) by ring.
    rewrite Hfactor2.
    rewrite <- sumN_scale_l.
    apply sumN_ext; intros t Ht.
    assert (Hinner :
      sumN N (fun j => Phi s j * (Phi t j * c t))
      = sumN N (fun j => (Phi s j * Phi t j) * c t)).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Hinner.
    rewrite sumN_scale_r.
    ring.
Qed.
