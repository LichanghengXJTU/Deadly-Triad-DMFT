From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0081_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cwR cpiR cmuR yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cw_vec : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      inv_sN *
        sumN N (fun j =>
          Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cw_vec t)))
      = sumN Sdim (fun t =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_vec t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cwR cpiR cmuR yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cw_vec.
  repeat match goal with |- _ /\ _ => split end.
  - destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cwR cpiR cmuR yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [Htraj [Hpair Hac]].
    exact Hpair.
  - intros s.
    assert (Hpt :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cw_vec t)))
      = sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * cw_vec t)))).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Hpt.
    rewrite sumN_scale_l.
    replace (inv_sN *
               (inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cw_vec t))))
      with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cw_vec t)))
      by ring.
    assert (Hs1 :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cw_vec t))
      = sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * cw_vec t)))).
    { assert (Hs1a :
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cw_vec t))
        = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * cw_vec t)))).
      { apply sumN_ext; intros j Hj. symmetry. apply sumN_scale_l. }
      rewrite Hs1a.
      apply sumN_comm. }
    rewrite Hs1.
    assert (Hs2 :
      (inv_sN * inv_sN) *
        sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * cw_vec t)))
      = sumN Sdim (fun t =>
          (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (Phi t j * cw_vec t)))).
    { symmetry. apply sumN_scale_l. }
    rewrite Hs2.
    apply sumN_ext; intros t Ht.
    unfold gram_from_Phi.
    assert (Hinner :
      sumN N (fun j => Phi s j * (Phi t j * cw_vec t))
      = sumN N (fun j => Phi s j * Phi t j) * cw_vec t).
    { transitivity (sumN N (fun j => (Phi s j * Phi t j) * cw_vec t)).
      - apply sumN_ext; intros j Hj; ring.
      - apply sumN_scale_r. }
    rewrite Hinner.
    ring.
Qed.
