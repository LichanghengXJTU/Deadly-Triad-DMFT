From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0068_step07_causal_saddle_reduction : forall
  (N M : nat) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R)
  (w_R : Vec) (X Xhat : Param3)
  (Phi : Mat) (c : Vec) (s : nat),
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
  /\
  (inv_sN * sumN N (fun j => Phi s j *
        (inv_sN * sumN N (fun t => Phi t j * c t))) =
   sumN N (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [_ [Hpair _]].
    simpl in Hpair.
    exact Hpair.
  - unfold gram_from_Phi.
    assert (HS : sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * c t))
                 = sumN N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    { transitivity (sumN N (fun j => sumN N (fun t => Phi s j * (Phi t j * c t)))).
      - apply sumN_ext. intros j Hj.
        symmetry.
        rewrite (sumN_scale_l N (Phi s j) (fun t => Phi t j * c t)).
        reflexivity.
      - transitivity (sumN N (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
        + apply sumN_comm.
        + apply sumN_ext. intros t Ht.
          rewrite <- (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)).
          apply sumN_ext. intros j Hj. ring.
    }
    assert (HL : inv_sN * sumN N (fun j => Phi s j *
                              (inv_sN * sumN N (fun t => Phi t j * c t)))
                 = (inv_sN * inv_sN) *
                   sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * c t))).
    { assert (H1 : sumN N (fun j => Phi s j *
                              (inv_sN * sumN N (fun t => Phi t j * c t)))
                     = sumN N (fun j => inv_sN *
                              (Phi s j * sumN N (fun t => Phi t j * c t)))).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite H1. rewrite sumN_scale_l. ring. }
    rewrite HL. rewrite HS.
    rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
      (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    apply sumN_ext. intros t Ht. ring.
Qed.
