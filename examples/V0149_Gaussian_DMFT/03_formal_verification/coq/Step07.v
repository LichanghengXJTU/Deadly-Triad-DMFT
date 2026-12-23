From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0149_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cwR cpiR cmuR yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cwv cpiv : Vec),
  (forall s : nat,
     inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cwv t)))
     = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cwv t)) /\
  (forall s : nat,
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cpiv t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpiv t)) /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0.
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cwR cpiR cmuR yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi cwv cpiv.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros s.
    assert (H1 :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cwv t)))
      = sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * cwv t)))).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite H1.
    rewrite sumN_scale_l.
    replace (inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cwv t))))
      with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cwv t))) by ring.
    assert (H2 :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cwv t))
      = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * cwv t)))).
    { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
    rewrite H2.
    rewrite sumN_comm.
    transitivity ((inv_sN * inv_sN) *
      sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * cwv t)).
    + f_equal.
      apply sumN_ext. intros t Ht.
      assert (H3 :
        sumN N (fun j => Phi s j * (Phi t j * cwv t))
        = sumN N (fun j => (Phi s j * Phi t j) * cwv t)).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite H3.
      apply sumN_scale_r.
    + symmetry.
      rewrite <- sumN_scale_l.
      apply sumN_ext. intros t Ht.
      unfold gram_from_Phi.
      ring.
  - intros s.
    assert (H1 :
      sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cpiv t)))
      = sumN M (fun j => inv_sM * (Psi s j * sumN Sdim (fun t => Psi t j * cpiv t)))).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite H1.
    rewrite sumN_scale_l.
    replace (inv_sM * (inv_sM * sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * cpiv t))))
      with ((inv_sM * inv_sM) * sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * cpiv t))) by ring.
    assert (H2 :
      sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * cpiv t))
      = sumN M (fun j => sumN Sdim (fun t => Psi s j * (Psi t j * cpiv t)))).
    { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
    rewrite H2.
    rewrite sumN_comm.
    transitivity ((inv_sM * inv_sM) *
      sumN Sdim (fun t => (sumN M (fun j => Psi s j * Psi t j)) * cpiv t)).
    + f_equal.
      apply sumN_ext. intros t Ht.
      assert (H3 :
        sumN M (fun j => Psi s j * (Psi t j * cpiv t))
        = sumN M (fun j => (Psi s j * Psi t j) * cpiv t)).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite H3.
      apply sumN_scale_r.
    + symmetry.
      rewrite <- sumN_scale_l.
      apply sumN_ext. intros t Ht.
      unfold gram_from_Phi.
      ring.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cwR cpiR cmuR yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [Htraj [Hpair HAC]].
    exact Hpair.
Qed.
