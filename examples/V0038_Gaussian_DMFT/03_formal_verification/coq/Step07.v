From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0038_step07_causal_saddle_reduction :
  forall (N M Kdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (inv_Phi : R) (c_phi : Vec),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    S_collective_pair B_r OP0 L0 = 0 /\
    (forall s : nat,
      inv_Phi * sumN N (fun j : nat =>
        Phi s j * (inv_Phi * sumN Kdim (fun t : nat => Phi t j * c_phi t)))
      = sumN Kdim (fun t : nat =>
          gram_from_Phi N (inv_Phi * inv_Phi) Phi s t * c_phi t)).
Proof.
  intros N M Kdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi inv_Phi c_phi.
  cbv zeta.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq16.
    cbv zeta in Heq16.
    destruct Heq16 as [Htraj [Hpair Hac]].
    exact Hpair.
  - intros s.
    unfold gram_from_Phi.
    assert (HL :
      inv_Phi * sumN N (fun j : nat =>
        Phi s j * (inv_Phi * sumN Kdim (fun t : nat => Phi t j * c_phi t)))
      = (inv_Phi * inv_Phi) * sumN N (fun j : nat =>
          Phi s j * sumN Kdim (fun t : nat => Phi t j * c_phi t))).
    {
      assert (Hext :
        sumN N (fun j : nat =>
          Phi s j * (inv_Phi * sumN Kdim (fun t : nat => Phi t j * c_phi t)))
        = sumN N (fun j : nat =>
            inv_Phi * (Phi s j * sumN Kdim (fun t : nat => Phi t j * c_phi t)))).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite Hext.
      rewrite sumN_scale_l.
      ring.
    }
    assert (HR :
      sumN Kdim (fun t : nat =>
        ((inv_Phi * inv_Phi) * sumN N (fun j : nat => Phi s j * Phi t j)) * c_phi t)
      = (inv_Phi * inv_Phi) * sumN N (fun j : nat =>
          Phi s j * sumN Kdim (fun t : nat => Phi t j * c_phi t))).
    {
      assert (HR1 :
        sumN Kdim (fun t : nat =>
          ((inv_Phi * inv_Phi) * sumN N (fun j : nat => Phi s j * Phi t j)) * c_phi t)
        = (inv_Phi * inv_Phi) * sumN Kdim (fun t : nat =>
            (sumN N (fun j : nat => Phi s j * Phi t j)) * c_phi t)).
      {
        transitivity (sumN Kdim (fun t : nat =>
          (inv_Phi * inv_Phi) *
            ((sumN N (fun j : nat => Phi s j * Phi t j)) * c_phi t))).
        { apply sumN_ext. intros t Ht. ring. }
        rewrite sumN_scale_l.
        reflexivity.
      }
      rewrite HR1.
      assert (HR2 :
        sumN Kdim (fun t : nat =>
          (sumN N (fun j : nat => Phi s j * Phi t j)) * c_phi t)
        = sumN Kdim (fun t : nat =>
            sumN N (fun j : nat => (Phi s j * Phi t j) * c_phi t))).
      {
        apply sumN_ext. intros t Ht.
        rewrite <- (sumN_scale_r N (c_phi t) (fun j : nat => Phi s j * Phi t j)).
        reflexivity.
      }
      rewrite HR2.
      rewrite (sumN_comm Kdim N (fun t j => (Phi s j * Phi t j) * c_phi t)).
      assert (Hinner :
        sumN N (fun j : nat =>
          sumN Kdim (fun t : nat => (Phi s j * Phi t j) * c_phi t))
        = sumN N (fun j : nat =>
            Phi s j * sumN Kdim (fun t : nat => Phi t j * c_phi t))).
      {
        apply sumN_ext. intros j Hj.
        transitivity (sumN Kdim (fun t : nat =>
          Phi s j * (Phi t j * c_phi t))).
        { apply sumN_ext. intros t Ht. ring. }
        rewrite sumN_scale_l.
        reflexivity.
      }
      rewrite Hinner.
      reflexivity.
    }
    rewrite HL.
    symmetry.
    exact HR.
Qed.
