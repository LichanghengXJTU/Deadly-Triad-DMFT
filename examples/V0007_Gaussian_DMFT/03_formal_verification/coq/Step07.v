From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0007_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (Sdim : nat) (invN inv_s : R) (c : Vec) (s : nat),
    invN = inv_s * inv_s ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    inv_s * sumN N (fun j : nat => Phi s j *
        (inv_s * sumN Sdim (fun t : nat => Phi t j * c t))) =
    sumN Sdim (fun t : nat => gram_from_Phi N invN Phi s t * c t).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Sdim invN inv_s c s Hinv.
  repeat match goal with
         |- _ /\ _ => split
         end.
  - destruct
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat)
      as [_ Hrest].
    destruct Hrest as [Hpair _].
    exact Hpair.
  - assert (HL : inv_s * sumN N (fun j : nat => Phi s j *
          (inv_s * sumN Sdim (fun t : nat => Phi t j * c t))) =
        invN * sumN N (fun j : nat => Phi s j *
          sumN Sdim (fun t : nat => Phi t j * c t))).
    {
      transitivity (inv_s * sumN N (fun j : nat => inv_s *
          (Phi s j * sumN Sdim (fun t : nat => Phi t j * c t)))).
      - apply f_equal; apply sumN_ext; intros j Hj; ring.
      - rewrite sumN_scale_l.
        replace (inv_s * (inv_s * sumN N (fun j : nat =>
            Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))))
          with ((inv_s * inv_s) * sumN N (fun j : nat =>
            Phi s j * sumN Sdim (fun t : nat => Phi t j * c t)))
          by ring.
        rewrite <- Hinv.
        reflexivity.
    }
    assert (HR : sumN Sdim (fun t : nat => gram_from_Phi N invN Phi s t * c t) =
        invN * sumN N (fun j : nat => Phi s j *
          sumN Sdim (fun t : nat => Phi t j * c t))).
    {
      unfold gram_from_Phi.
      assert (H1 : sumN Sdim (fun t : nat =>
          (invN * sumN N (fun j : nat => Phi s j * Phi t j)) * c t) =
        sumN Sdim (fun t : nat =>
          invN * (sumN N (fun j : nat => Phi s j * Phi t j) * c t))).
      { apply sumN_ext; intros t Ht; ring. }
      rewrite H1.
      rewrite sumN_scale_l.
      f_equal.
      assert (H2 : forall t : nat,
          sumN N (fun j : nat => Phi s j * Phi t j) * c t =
          sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
      { intros t; symmetry; apply sumN_scale_r. }
      transitivity (sumN Sdim (fun t : nat =>
          sumN N (fun j : nat => (Phi s j * Phi t j) * c t))).
      - apply sumN_ext; intros t Ht; apply H2.
      - rewrite sumN_comm.
        apply sumN_ext; intros j Hj.
        assert (Hinner : sumN Sdim (fun t : nat =>
            (Phi s j * Phi t j) * c t) =
          sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t))).
        { apply sumN_ext; intros t Ht; ring. }
        rewrite Hinner.
        apply sumN_scale_l.
    }
    rewrite HL.
    symmetry; exact HR.
Qed.
