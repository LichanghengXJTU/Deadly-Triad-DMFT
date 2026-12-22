From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0117_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sm : nat) (Phi : Mat) (c : Vec) (inv_s : R),
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
  /\
  (forall s : nat, (s < Sm)%nat ->
     inv_s * sumN N (fun j => Phi s j *
        (inv_s * sumN Sm (fun t => Phi t j * c t)))
     =
     sumN Sm (fun t =>
        gram_from_Phi N (inv_s * inv_s) Phi s t * c t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Sm Phi c inv_s.
  repeat match goal with
  | |- ?A /\ ?B => split
  end.
  - pose proof
       (eq16_causal_saddle_traj_and_susceptibility_reduction
          N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
          yD ytau Fw Fpi Fmu
          Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
          LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    simpl in H16.
    destruct H16 as [_ [HScol _]].
    exact HScol.
  - intros s Hs.
    unfold gram_from_Phi.
    assert (Hstep1 :
      inv_s * sumN N (fun j => Phi s j *
          (inv_s * sumN Sm (fun t => Phi t j * c t)))
      = (inv_s * inv_s) *
        sumN N (fun j => Phi s j * sumN Sm (fun t => Phi t j * c t))).
    { assert (H :
        sumN N (fun j => Phi s j *
            (inv_s * sumN Sm (fun t => Phi t j * c t)))
        = inv_s *
          sumN N (fun j => Phi s j * sumN Sm (fun t => Phi t j * c t))).
      { rewrite <- (sumN_scale_l N inv_s
            (fun j => Phi s j * sumN Sm (fun t => Phi t j * c t))).
        apply sumN_ext; intros j Hj; ring. }
      rewrite H; ring. }
    rewrite Hstep1.
    assert (Hstep2 :
      sumN N (fun j => Phi s j * sumN Sm (fun t => Phi t j * c t))
      = sumN Sm (fun t =>
          sumN N (fun j => Phi s j * (Phi t j * c t)))).
    { assert (Hinner :
        sumN N (fun j => Phi s j * sumN Sm (fun t => Phi t j * c t))
        = sumN N (fun j =>
            sumN Sm (fun t => Phi s j * (Phi t j * c t)))).
      { apply sumN_ext; intros j Hj.
        symmetry. apply sumN_scale_l. }
      rewrite Hinner.
      apply sumN_comm. }
    rewrite Hstep2.
    assert (Hstep3 :
      sumN Sm (fun t =>
          sumN N (fun j => Phi s j * (Phi t j * c t)))
      = sumN Sm (fun t =>
          (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    { apply sumN_ext; intros t Ht.
      transitivity (sumN N (fun j => (Phi s j * Phi t j) * c t)).
      - apply sumN_ext; intros j Hj; ring.
      - apply sumN_scale_r. }
    rewrite Hstep3.
    rewrite <- (sumN_scale_l Sm (inv_s * inv_s)
      (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    apply sumN_ext; intros t Ht; ring.
Qed.
