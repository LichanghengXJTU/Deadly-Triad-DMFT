From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0029_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec),
    (S_collective_pair B_r
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
    (forall s : nat,
       inv_sN * sumN N
         (fun i => Phi s i *
                    (inv_sN * sumN N (fun j => Phi j i * c j)))
       = sumN N
           (fun j => gram_from_Phi N (inv_sN * inv_sN) Phi s j * c j)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu
         cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    unfold gram_from_Phi.
    assert (HA :
      inv_sN * sumN N
        (fun i => Phi s i * (inv_sN * sumN N (fun j => Phi j i * c j)))
      = sumN N
          (fun i => sumN N
            (fun j => (inv_sN * inv_sN) *
                       (Phi s i * (Phi j i * c j))))).
    { rewrite <- (sumN_scale_l N inv_sN
          (fun i => Phi s i *
                     (inv_sN * sumN N (fun j => Phi j i * c j)))).
      apply sumN_ext; intros i Hi.
      replace (inv_sN *
                 (Phi s i * (inv_sN * sumN N (fun j => Phi j i * c j))))
        with ((inv_sN * inv_sN) *
              (Phi s i * sumN N (fun j => Phi j i * c j))) by ring.
      rewrite <- (sumN_scale_l N (Phi s i)
                    (fun j => Phi j i * c j)).
      rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
                    (fun j => Phi s i * (Phi j i * c j))).
      reflexivity. }
    rewrite HA.
    rewrite sumN_comm.
    apply sumN_ext; intros j Hj.
    transitivity ((inv_sN * inv_sN) *
      sumN N (fun i => (Phi s i * Phi j i) * c j)).
    + rewrite (sumN_scale_l N (inv_sN * inv_sN)
                 (fun i => Phi s i * (Phi j i * c j))).
      f_equal.
      apply sumN_ext; intros i Hi; ring.
    + rewrite (sumN_scale_r N (c j) (fun i => Phi s i * Phi j i)).
      ring.
Qed.
