From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0093_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
        - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    inv_sN * sumN N
      (fun j : nat => Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
      = sumN Sdim
          (fun t : nat => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c s.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
       yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair _HAC]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact Hpair.
  - exact Htraj.
  - assert (Hinner : forall j : nat,
      Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t))
      = inv_sN * sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t)).
    { intro j.
      replace (Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
        with (inv_sN * (Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))) by ring.
      rewrite <- (sumN_scale_l Sdim (Phi s j)
        (fun t : nat => Phi t j * c t)).
      assert (Hsum :
        sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t))
        = sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t)).
      { apply sumN_ext. intros t Ht. ring. }
      rewrite Hsum.
      reflexivity. }
    assert (Houter :
      sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
      = sumN N (fun j : nat =>
          inv_sN * sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t))).
    { apply sumN_ext. intros j Hj. apply Hinner. }
    rewrite Houter.
    rewrite (sumN_scale_l N inv_sN
      (fun j : nat => sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t))).
    replace
      (inv_sN * (inv_sN * sumN N
        (fun j : nat => sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t))))
      with ((inv_sN * inv_sN) * sumN N
        (fun j : nat => sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t))) by ring.
    rewrite (sumN_comm N Sdim
      (fun (j t : nat) => (Phi s j * Phi t j) * c t)).
    rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
      (fun t : nat => sumN N (fun j : nat => (Phi s j * Phi t j) * c t))).
    apply sumN_ext.
    intros t Ht.
    unfold gram_from_Phi.
    rewrite (sumN_scale_r N (c t) (fun j : nat => Phi s j * Phi t j)).
    ring.
Qed.
