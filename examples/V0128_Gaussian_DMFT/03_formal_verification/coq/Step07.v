From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_v0128_kernel_span_projection :
  forall (N Sdim : nat) (Phi : Mat) (cw_kernel : Vec) (invSqN : R) (s : nat),
    invSqN * sumN N (fun j : nat => Phi s j *
      (invSqN * sumN Sdim (fun t : nat => Phi t j * cw_kernel t)))
    = sumN Sdim (fun t : nat =>
        gram_from_Phi N (invSqN * invSqN) Phi s t * cw_kernel t).
Proof.
  intros N Sdim Phi cw_kernel invSqN s.
  unfold gram_from_Phi.
  rewrite <- sumN_scale_l.
  transitivity (sumN N (fun j : nat =>
    sumN Sdim (fun t : nat =>
      (invSqN * invSqN) * Phi s j * Phi t j * cw_kernel t))).
  - apply sumN_ext; intros j Hj.
    rewrite <- sumN_scale_l.
    rewrite <- sumN_scale_l.
    rewrite <- sumN_scale_l.
    apply sumN_ext; intros t Ht.
    ring.
  - transitivity (sumN Sdim (fun t : nat =>
        sumN N (fun j : nat =>
          ((invSqN * invSqN) * cw_kernel t) * (Phi s j * Phi t j)))).
    + rewrite sumN_comm.
      apply sumN_ext; intros t Ht.
      apply sumN_ext; intros j Hj.
      ring.
    + apply sumN_ext; intros t Ht.
      rewrite sumN_scale_l.
      ring.
Qed.

Theorem v0128_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cw_kernel : Vec) (invSqN : R),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ (forall s : nat,
          invSqN * sumN N (fun j : nat => Phi s j *
            (invSqN * sumN Sdim (fun t : nat => Phi t j * cw_kernel t)))
          = sumN Sdim (fun t : nat =>
              gram_from_Phi N (invSqN * invSqN) Phi s t * cw_kernel t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cw_kernel invSqN.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hcoll _]].
    exact Hcoll.
  - intros s.
    exact (Step07_v0128_kernel_span_projection N Sdim Phi cw_kernel invSqN s).
Qed.
