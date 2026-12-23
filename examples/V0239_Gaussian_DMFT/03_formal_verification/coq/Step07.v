From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_OP0
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R) : CollectiveOP :=
  zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm.

Definition step07_L0
  (LUwd LUwt LUpd LUpt LUmd LUmt : R) : ConjugateOP :=
  zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt.

Lemma step07_kernel_span :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N Sdim inv_sN Phi c s.
  unfold gram_from_Phi.
  assert (H1 : sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
             = inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
  { rewrite <- (sumN_scale_l N inv_sN
      (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
    apply sumN_ext. intros j Hj. ring. }
  rewrite H1.
  assert (H2 : sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
             = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
  rewrite H2.
  rewrite sumN_comm.
  assert (H4 : sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))
             = sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext. intros t Ht.
    transitivity (sumN N (fun j => (Phi s j * Phi t j) * c t)).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_r. }
  rewrite H4.
  transitivity ((inv_sN * inv_sN) *
    sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
  { ring. }
  rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
      (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
  apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0239_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (C : Param4),
    S_collective_pair B_r
      (step07_OP0 Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (step07_L0 LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (step07_OP0 Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (step07_L0 LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    (forall s : nat,
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * (p4_w C) t)))
      = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * (p4_w C) t)) /\
    (forall s : nat,
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * (p4_aux C) t)))
      = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * (p4_aux C) t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi C.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    unfold step07_OP0, step07_L0.
    exact Hpair.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [Htraj _].
    unfold step07_OP0, step07_L0.
    exact Htraj.
  - intro s.
    apply (step07_kernel_span N Sdim inv_sN Phi (p4_w C) s).
  - intro s.
    apply (step07_kernel_span M Sdim inv_sM Psi (p4_aux C) s).
Qed.
