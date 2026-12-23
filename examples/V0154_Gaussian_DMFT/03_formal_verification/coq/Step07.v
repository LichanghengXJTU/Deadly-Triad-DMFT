From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0154_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cwA cpiA cmuA yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cwVec : Vec) (s : nat),
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  S_collective_pair B_r OP0 L0 = 0 /\
  S_traj_single_exponent cwA cpiA cmuA yD ytau Fw Fpi Fmu OP0 L0 =
    - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  (inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cwVec t)))
     = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cwVec t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cwA cpiA cmuA
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cwVec s.
  simpl.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
                N M KB B_r inv_sN inv_sM gamma kw kpi kmu cwA cpiA cmuA
                yD ytau Fw Fpi Fmu
                Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
                LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  simpl in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - unfold gram_from_Phi.
    assert (HL1 :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cwVec t)))
      = inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cwVec t))).
    { transitivity
        (sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * cwVec t)))).
      - apply sumN_ext. intros j Hj. ring.
      - apply sumN_scale_l. }
    rewrite HL1.
    assert (HL2 :
      inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cwVec t)))
      = (inv_sN * inv_sN) *
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cwVec t))).
    { ring. }
    rewrite HL2.
    assert (HR1 :
      sumN Sdim (fun t => (inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi t j)) * cwVec t)
      = (inv_sN * inv_sN) *
        sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * cwVec t)).
    { transitivity
        (sumN Sdim (fun t => (inv_sN * inv_sN) *
          (sumN N (fun j => Phi s j * Phi t j) * cwVec t))).
      - apply sumN_ext. intros t Ht. ring.
      - apply sumN_scale_l. }
    rewrite HR1.
    assert (Hinner :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cwVec t))
      = sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * cwVec t)).
    {
      assert (Hs1 :
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cwVec t))
        = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * cwVec t)))).
      { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
      rewrite Hs1.
      rewrite (sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * cwVec t))).
      assert (Hs2 :
        sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * cwVec t)))
        = sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * cwVec t)).
      { apply sumN_ext. intros t Ht.
        rewrite <- sumN_scale_r.
        apply sumN_ext. intros j Hj. ring. }
      exact Hs2.
    }
    rewrite Hinner.
    reflexivity.
Qed.
