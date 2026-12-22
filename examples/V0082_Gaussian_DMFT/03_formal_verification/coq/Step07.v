From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_gram_projection :
  forall (N Samples : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s0 : nat),
    inv_sN * sumN N
      (fun j => Phi s0 j * (inv_sN * sumN Samples (fun t => Phi t j * c t)))
    = sumN Samples
      (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s0 t * c t).
Proof.
  intros N Samples inv_sN Phi c s0.
  unfold gram_from_Phi.
  assert (Hscale :
    inv_sN * sumN N
      (fun j => Phi s0 j * (inv_sN * sumN Samples (fun t => Phi t j * c t)))
    = (inv_sN * inv_sN) * sumN N
      (fun j => Phi s0 j * sumN Samples (fun t => Phi t j * c t))).
  {
    rewrite <- (sumN_scale_l N inv_sN
      (fun j => Phi s0 j * (inv_sN * sumN Samples (fun t => Phi t j * c t)))).
    rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
      (fun j => Phi s0 j * sumN Samples (fun t => Phi t j * c t))).
    apply sumN_ext.
    intros j Hj.
    ring.
  }
  rewrite Hscale.
  assert (Hcomm :
    sumN N (fun j => Phi s0 j * sumN Samples (fun t => Phi t j * c t))
    = sumN Samples
       (fun t => (sumN N (fun j => Phi s0 j * Phi t j)) * c t)).
  {
    transitivity
      (sumN N (fun j => sumN Samples (fun t => Phi s0 j * (Phi t j * c t)))).
    {
      apply sumN_ext.
      intros j Hj.
      rewrite <- (sumN_scale_l Samples (Phi s0 j)
        (fun t => Phi t j * c t)).
      apply sumN_ext.
      intros t Ht.
      ring.
    }
    {
      rewrite sumN_comm.
      apply sumN_ext.
      intros t Ht.
      rewrite <- (sumN_scale_r N (c t)
        (fun j => Phi s0 j * Phi t j)).
      apply sumN_ext.
      intros j Hj.
      ring.
    }
  }
  rewrite Hcomm.
  rewrite <- (sumN_scale_l Samples (inv_sN * inv_sN)
    (fun t => (sumN N (fun j => Phi s0 j * Phi t j)) * c t)).
  apply sumN_ext.
  intros t Ht.
  ring.
Qed.

Theorem v0082_step07_causal_saddle_reduction :
  forall (N M Samples : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (inv_sPhi inv_sPsi : R) (Phi Psi : Mat)
    (c_w c_pi c_eta : Vec) (s0 : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ inv_sPhi * sumN N (fun j => Phi s0 j *
         (inv_sPhi * sumN Samples (fun t => Phi t j * c_w t)))
       = sumN Samples (fun t =>
           gram_from_Phi N (inv_sPhi * inv_sPhi) Phi s0 t * c_w t)
    /\ inv_sPsi * sumN M (fun j => Psi s0 j *
         (inv_sPsi * sumN Samples (fun t => Psi t j * c_pi t)))
       = sumN Samples (fun t =>
           gram_from_Phi M (inv_sPsi * inv_sPsi) Psi s0 t * c_pi t)
    /\ inv_sPsi * sumN M (fun j => Psi s0 j *
         (inv_sPsi * sumN Samples (fun t => Psi t j * c_eta t)))
       = sumN Samples (fun t =>
           gram_from_Phi M (inv_sPsi * inv_sPsi) Psi s0 t * c_eta t).
Proof.
  intros N M Samples KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         inv_sPhi inv_sPsi Phi Psi c_w c_pi c_eta s0.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
       yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H.
    cbv zeta in H.
    destruct H as [_ [Hpair _]].
    exact Hpair.
  - apply step07_gram_projection.
  - apply step07_gram_projection.
  - apply step07_gram_projection.
Qed.
