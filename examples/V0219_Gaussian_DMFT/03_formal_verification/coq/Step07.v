From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0219_step07_causal_saddle_reduction :
  forall (S N M : nat) (Phi : Mat) (c_w : Vec)
         (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw_sc cpi_sc cmu_sc
          yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3),
    (forall s : nat,
       inv_sN * sumN N
         (fun j : nat =>
            Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c_w t)))
       = sumN S
           (fun t : nat =>
              gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t))
    /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0.
Proof.
  intros S N M Phi c_w KB
         B_r inv_sN inv_sM gamma kw kpi kmu cw_sc cpi_sc cmu_sc
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat.
  repeat match goal with |- _ /\ _ => split end.
  - intros s.
    unfold gram_from_Phi.
    assert (Hlhs1 :
      sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c_w t)))
      = inv_sN * sumN N
          (fun j : nat =>
             Phi s j * sumN S (fun t : nat => Phi t j * c_w t))).
    { transitivity
        (sumN N (fun j : nat =>
           inv_sN * (Phi s j * sumN S (fun t : nat => Phi t j * c_w t)))).
      - apply sumN_ext; intros j Hj; ring.
      - apply sumN_scale_l. }
    rewrite Hlhs1.
    assert (Hinner :
      sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c_w t))
      = sumN S (fun t : nat =>
          (sumN N (fun j : nat => Phi s j * Phi t j)) * c_w t)).
    { transitivity
        (sumN N (fun j : nat =>
           sumN S (fun t : nat => Phi s j * (Phi t j * c_w t)))).
      - apply sumN_ext; intros j Hj.
        symmetry. apply sumN_scale_l.
      - transitivity
          (sumN S (fun t : nat =>
             sumN N (fun j : nat => Phi s j * (Phi t j * c_w t)))).
        + apply sumN_comm.
        + apply sumN_ext; intros t Ht.
          transitivity
            (sumN N (fun j : nat => (Phi s j * Phi t j) * c_w t)).
          * apply sumN_ext; intros j Hj; ring.
          * apply sumN_scale_r. }
    rewrite Hinner.
    assert (Hrhs1 :
      sumN S (fun t : nat =>
        (inv_sN * inv_sN) * sumN N (fun j : nat => Phi s j * Phi t j) * c_w t)
      = (inv_sN * inv_sN) * sumN S
          (fun t : nat =>
             (sumN N (fun j : nat => Phi s j * Phi t j)) * c_w t)).
    { transitivity
        (sumN S (fun t : nat =>
           (inv_sN * inv_sN) *
             ((sumN N (fun j : nat => Phi s j * Phi t j)) * c_w t))).
      - apply sumN_ext; intros t Ht; ring.
      - apply sumN_scale_l. }
    rewrite Hrhs1.
    ring.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw_sc cpi_sc cmu_sc
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
Qed.
