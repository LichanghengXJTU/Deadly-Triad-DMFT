From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0018_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (inv_N : R) (Phi : Mat) (c : Vec),
    inv_sN * inv_sN = inv_N ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      inv_sN * sumN N (fun j => Phi s j *
        (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
      =
      sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * c t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat inv_N Phi c Heq.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    unfold gram_from_Phi.
    rewrite <- Heq.
    assert (Hinner : forall j : nat,
      Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)) =
      inv_sN * sumN Sdim (fun t => Phi s j * (Phi t j * c t))).
    { intros j.
      rewrite (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)).
      ring. }
    assert (Hsum1 :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t))) =
      sumN N (fun j => inv_sN * sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
    { apply sumN_ext. intros j _. exact (Hinner j). }
    rewrite Hsum1.
    rewrite (sumN_scale_l N inv_sN
      (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
    assert (Hcomm :
      sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t))) =
      sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
    { apply sumN_comm. }
    rewrite Hcomm.
    assert (Hinner_t : forall t : nat,
      sumN N (fun j => Phi s j * (Phi t j * c t)) =
      (sumN N (fun j => Phi s j * Phi t j)) * c t).
    { intros t.
      transitivity (sumN N (fun j => (Phi s j * Phi t j) * c t)).
      { apply sumN_ext. intros j _. ring. }
      { apply (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)). } }
    assert (Hsum_t :
      sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) =
      sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    { apply sumN_ext. intros t _. exact (Hinner_t t). }
    rewrite Hsum_t.
    transitivity
      ((inv_sN * inv_sN) *
        sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    { ring. }
    rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
      (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    apply sumN_ext.
    intros t _.
    ring.
Qed.
