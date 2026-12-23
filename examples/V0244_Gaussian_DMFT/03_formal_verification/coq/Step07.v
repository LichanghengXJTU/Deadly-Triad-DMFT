From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_span_vec (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun n => inv_sN * sumN S (fun t => Phi t n * c t).

Lemma step07_kernel_span_projection :
  forall (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun n => Phi s n * step07_span_vec S N inv_sN Phi c n)
    = sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros S N inv_sN Phi c s.
  unfold step07_span_vec.
  assert (H1 : forall n,
    Phi s n * (inv_sN * sumN S (fun t => Phi t n * c t))
    = inv_sN * (Phi s n * sumN S (fun t => Phi t n * c t))).
  { intro n. ring. }
  rewrite (sumN_ext N _ _ (fun n _ => H1 n)).
  rewrite sumN_scale_l.
  replace (inv_sN * (inv_sN * sumN N (fun n => Phi s n * sumN S (fun t => Phi t n * c t))))
    with ((inv_sN * inv_sN) * sumN N (fun n => Phi s n * sumN S (fun t => Phi t n * c t))) by ring.
  assert (Hinner : forall n,
    Phi s n * sumN S (fun t => Phi t n * c t)
    = sumN S (fun t => Phi s n * (Phi t n * c t))).
  { intro n. symmetry. apply sumN_scale_l. }
  rewrite (sumN_ext N _ _ (fun n _ => Hinner n)).
  rewrite sumN_comm.
  assert (H2 : forall t,
    sumN N (fun n => Phi s n * (Phi t n * c t))
    = sumN N (fun n => Phi s n * Phi t n) * c t).
  { intro t.
    transitivity (sumN N (fun n => (Phi s n * Phi t n) * c t)).
    - apply sumN_ext. intros n Hn. ring.
    - apply sumN_scale_r. }
  rewrite (sumN_ext S _ _ (fun t _ => H2 t)).
  rewrite <- sumN_scale_l.
  unfold gram_from_Phi.
  apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0244_step07_causal_saddle_reduction :
  forall (S N M : nat) (KB : KernelBlocks)
         (Phi Psi : Mat) (cwv cpiv cmuv cetav : Vec)
         (inv_sN inv_sM B_r gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param4),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ (forall s,
          inv_sN * sumN N (fun n => Phi s n * step07_span_vec S N inv_sN Phi cwv n)
          = sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cwv t))
    /\ (forall s,
          inv_sM * sumN M (fun n => Psi s n * step07_span_vec S M inv_sM Psi cpiv n)
          = sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpiv t))
    /\ (forall s,
          inv_sM * sumN M (fun n => Psi s n * step07_span_vec S M inv_sM Psi cmuv n)
          = sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cmuv t))
    /\ (forall s,
          inv_sM * sumN M (fun n => Psi s n * step07_span_vec S M inv_sM Psi cetav n)
          = sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cetav t)).
Proof.
  intros S N M KB Phi Psi cwv cpiv cmuv cetav
         inv_sN inv_sM B_r gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R
        (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
        (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [HS_pair _]].
    exact HS_pair.
  - intros s. exact (step07_kernel_span_projection S N inv_sN Phi cwv s).
  - intros s. exact (step07_kernel_span_projection S M inv_sM Psi cpiv s).
  - intros s. exact (step07_kernel_span_projection S M inv_sM Psi cmuv s).
  - intros s. exact (step07_kernel_span_projection S M inv_sM Psi cetav s).
Qed.
