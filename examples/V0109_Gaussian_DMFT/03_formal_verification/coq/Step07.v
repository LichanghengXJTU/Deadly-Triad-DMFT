From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0109_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi : Mat) (c : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\
    (forall s : nat,
      inv_sN * sumN N (fun j : nat => Phi s j *
        (inv_sN * sumN N (fun i : nat => Phi i j * c i))) =
      sumN N (fun i : nat =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s i * c i)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  destruct H16 as [_ [Hpair _]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - intros s.
    unfold gram_from_Phi.
    assert (Hext1 : forall j : nat, (j < N)%nat ->
      inv_sN * (Phi s j * (inv_sN * sumN N (fun i : nat => Phi i j * c i)))
      = (inv_sN * inv_sN) * sumN N (fun i : nat => Phi s j * (Phi i j * c i))).
    { intros j Hj.
      rewrite (sumN_scale_l N (Phi s j) (fun i : nat => Phi i j * c i)).
      ring. }
    rewrite <- (sumN_scale_l N inv_sN
      (fun j : nat => Phi s j * (inv_sN * sumN N (fun i : nat => Phi i j * c i)))).
    rewrite (sumN_ext N
      (fun j : nat => inv_sN * (Phi s j * (inv_sN * sumN N (fun i : nat => Phi i j * c i))))
      (fun j : nat => (inv_sN * inv_sN) * sumN N (fun i : nat => Phi s j * (Phi i j * c i)))
      Hext1).
    rewrite (sumN_scale_l N (inv_sN * inv_sN)
      (fun j : nat => sumN N (fun i : nat => Phi s j * (Phi i j * c i)))).
    rewrite (sumN_comm N N (fun j i : nat => Phi s j * (Phi i j * c i))).
    assert (Hext2 : forall i : nat, (i < N)%nat ->
      sumN N (fun j : nat => Phi s j * (Phi i j * c i))
      = (sumN N (fun j : nat => Phi s j * Phi i j)) * c i).
    { intros i Hi.
      assert (Hmid : sumN N (fun j : nat => Phi s j * (Phi i j * c i))
                   = sumN N (fun j : nat => (Phi s j * Phi i j) * c i)).
      { apply sumN_ext; intros j Hj; ring. }
      rewrite Hmid.
      apply sumN_scale_r. }
    rewrite (sumN_ext N
      (fun i : nat => sumN N (fun j : nat => Phi s j * (Phi i j * c i)))
      (fun i : nat => (sumN N (fun j : nat => Phi s j * Phi i j)) * c i)
      Hext2).
    rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
      (fun i : nat => (sumN N (fun j : nat => Phi s j * Phi i j)) * c i)).
    apply sumN_ext; intros i Hi; ring.
Qed.
