From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0245_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3),
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
  = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  (forall (Sdim Ndim : nat) (Phi : Mat) (inv_N : R) (c_w : nat -> R) (s : nat),
    (s < Sdim)%nat ->
    inv_N * sumN Ndim (fun j => Phi s j * (inv_N * sumN Sdim (fun t => Phi t j * c_w t)))
    = sumN Sdim (fun t => gram_from_Phi Ndim (inv_N * inv_N) Phi s t * c_w t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq.
  cbv zeta in Heq.
  destruct Heq as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - intros Sdim Ndim Phi inv_N c_w s Hs.
    unfold gram_from_Phi.
    assert (Hj : forall j : nat,
      Phi s j * (inv_N * sumN Sdim (fun t => Phi t j * c_w t))
      = inv_N * sumN Sdim (fun t => Phi s j * Phi t j * c_w t)).
    { intros j.
      replace (Phi s j * (inv_N * sumN Sdim (fun t => Phi t j * c_w t)))
        with (inv_N * (Phi s j * sumN Sdim (fun t => Phi t j * c_w t))) by ring.
      assert (Hinner : Phi s j * sumN Sdim (fun t => Phi t j * c_w t)
        = sumN Sdim (fun t => Phi s j * Phi t j * c_w t)).
      { rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c_w t)).
        apply sumN_ext.
        intros t Ht.
        ring. }
      rewrite Hinner.
      reflexivity. }
    rewrite (sumN_ext Ndim
      (fun j => Phi s j * (inv_N * sumN Sdim (fun t => Phi t j * c_w t)))
      (fun j => inv_N * sumN Sdim (fun t => Phi s j * Phi t j * c_w t))
      (fun j Hjlt => Hj j)).
    rewrite (sumN_scale_l Ndim inv_N
      (fun j => sumN Sdim (fun t => Phi s j * Phi t j * c_w t))).
    replace (inv_N * (inv_N * sumN Ndim (fun j => sumN Sdim (fun t => Phi s j * Phi t j * c_w t))))
      with ((inv_N * inv_N) * sumN Ndim (fun j => sumN Sdim (fun t => Phi s j * Phi t j * c_w t))) by ring.
    rewrite (sumN_comm Ndim Sdim (fun j t => Phi s j * Phi t j * c_w t)).
    rewrite <- (sumN_scale_l Sdim (inv_N * inv_N)
      (fun t => sumN Ndim (fun j => Phi s j * Phi t j * c_w t))).
    apply sumN_ext.
    intros t Ht.
    rewrite (sumN_scale_r Ndim (c_w t) (fun j => Phi s j * Phi t j)).
    ring.
Qed.
