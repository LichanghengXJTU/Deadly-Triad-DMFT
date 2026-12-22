From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0006_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3) (Phi : Mat) (cK : Vec),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall a : nat,
       inv_sN * dot N
         (fun j => inv_sN * sumN Sdim (fun t => Phi t j * cK t))
         (fun j => Phi a j)
       = sumN Sdim
           (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi a t * cK t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cK.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
       yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair _]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact Htraj.
  - exact Hpair.
  - intros a.
    unfold dot, gram_from_Phi.
    assert (Hinner :
      sumN N
        (fun j =>
           (inv_sN * sumN Sdim (fun t => Phi t j * cK t)) * Phi a j)
      = inv_sN *
        sumN N
          (fun j => Phi a j * sumN Sdim (fun t => Phi t j * cK t))).
    {
      rewrite <- (sumN_scale_l N inv_sN
                    (fun j => Phi a j * sumN Sdim (fun t => Phi t j * cK t))).
      apply sumN_ext; intros j _; ring.
    }
    rewrite Hinner.
    assert (Hscale :
      inv_sN *
        (inv_sN *
           sumN N
             (fun j => Phi a j * sumN Sdim (fun t => Phi t j * cK t)))
      = (inv_sN * inv_sN) *
        sumN N
          (fun j => Phi a j * sumN Sdim (fun t => Phi t j * cK t))) by ring.
    rewrite Hscale.
    assert (Hexpand :
      sumN N
        (fun j => Phi a j * sumN Sdim (fun t => Phi t j * cK t))
      = sumN N
          (fun j =>
             sumN Sdim (fun t => Phi a j * (Phi t j * cK t)))).
    {
      apply sumN_ext; intros j _.
      rewrite <- (sumN_scale_l Sdim (Phi a j)
                    (fun t => Phi t j * cK t)).
      apply sumN_ext; intros t _; ring.
    }
    rewrite Hexpand.
    rewrite sumN_comm.
    rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
                  (fun t =>
                     sumN N (fun j => Phi a j * (Phi t j * cK t)))).
    apply sumN_ext; intros t _.
    assert (Ht :
      sumN N (fun j => Phi a j * (Phi t j * cK t))
      = (sumN N (fun j => Phi a j * Phi t j)) * cK t).
    {
      rewrite <- (sumN_scale_r N (cK t)
                    (fun j => Phi a j * Phi t j)).
      apply sumN_ext; intros j _; ring.
    }
    rewrite Ht.
    ring.
Qed.
