From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_kernel_span_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    sumN N (fun i => Phi s i * (inv_sN * sumN Sdim (fun t => Phi t i * c t)))
    = sumN Sdim (fun t => gram_from_Phi N inv_sN Phi s t * c t).
Proof.
  intros N Sdim inv_sN Phi c s.
  transitivity
    (inv_sN * sumN N (fun i => Phi s i * sumN Sdim (fun t => Phi t i * c t))).
  { transitivity
      (sumN N (fun i => inv_sN * (Phi s i * sumN Sdim (fun t => Phi t i * c t)))).
    - apply sumN_ext. intros i Hi. ring.
    - apply sumN_scale_l.
  }
  transitivity
    (inv_sN * sumN N (fun i => sumN Sdim (fun t => (Phi s i * Phi t i) * c t))).
  { f_equal. apply sumN_ext. intros i Hi.
    rewrite <- sumN_scale_l.
    apply sumN_ext. intros t Ht. ring.
  }
  rewrite sumN_comm.
  transitivity
    (inv_sN * sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
  { f_equal. apply sumN_ext. intros t Ht.
    apply sumN_scale_r.
  }
  rewrite <- sumN_scale_l.
  apply sumN_ext. intros t Ht.
  unfold gram_from_Phi. ring.
Qed.

Theorem v0242_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_w : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    sumN N (fun i => Phi s i * (inv_sN * sumN Sdim (fun t => Phi t i * c_w t)))
      = sumN Sdim (fun t => gram_from_Phi N inv_sN Phi s t * c_w t).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
    yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w s.
  destruct
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
      yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat)
    as [Htraj [Hpair _HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - apply Step07_kernel_span_projection.
Qed.
