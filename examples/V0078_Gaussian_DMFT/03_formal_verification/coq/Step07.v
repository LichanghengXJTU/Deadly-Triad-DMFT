From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0078_step07_causal_saddle_reduction :
  forall (S N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi : Mat) (c_w : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ (forall s : nat, (s < S)%nat ->
        inv_sN * sumN N (fun j => Phi s j *
          (inv_sN * sumN S (fun t => Phi t j * c_w t)))
        = sumN S (fun t =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)).
Proof.
  intros S N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau
         Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbn zeta in H16.
    destruct H16 as [Htraj [Hcoll Hac]].
    exact Hcoll.
  - intros s Hs.
    unfold gram_from_Phi.
    transitivity
      (inv_sN * (inv_sN *
        sumN N (fun j =>
          sumN S (fun t => (Phi s j * Phi t j) * c_w t)))).
    + f_equal.
      assert (Hrow : forall j : nat, (j < N)%nat ->
          Phi s j * (inv_sN * sumN S (fun t => Phi t j * c_w t))
          = inv_sN * sumN S (fun t => (Phi s j * Phi t j) * c_w t)).
      { intros j Hj.
        assert (Hfact :
            sumN S (fun t => (Phi s j * Phi t j) * c_w t)
            = Phi s j * sumN S (fun t => Phi t j * c_w t)).
        { rewrite <- sumN_scale_l.
          apply sumN_ext. intros t Ht. ring. }
        rewrite Hfact. ring. }
      rewrite (sumN_ext N
        (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c_w t)))
        (fun j => inv_sN * sumN S (fun t => (Phi s j * Phi t j) * c_w t))
        Hrow).
      rewrite sumN_scale_l.
      reflexivity.
    + assert (Hcomm :
          sumN N (fun j => sumN S (fun t => (Phi s j * Phi t j) * c_w t))
          = sumN S (fun t => sumN N (fun j => (Phi s j * Phi t j) * c_w t))).
      { apply sumN_comm. }
      rewrite Hcomm.
      replace
        (inv_sN * (inv_sN *
          sumN S (fun t => sumN N (fun j => (Phi s j * Phi t j) * c_w t))))
        with
        ((inv_sN * inv_sN) *
          sumN S (fun t => sumN N (fun j => (Phi s j * Phi t j) * c_w t)))
        by ring.
      rewrite <- sumN_scale_l.
      apply sumN_ext. intros t Ht.
      rewrite sumN_scale_r.
      ring.
Qed.
