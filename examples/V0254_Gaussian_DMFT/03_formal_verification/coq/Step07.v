From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_span_projection :
  forall (N Sdim : nat) (inv_N : R) (Phi : Mat) (c : Vec) (s : nat),
    sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * c t) =
    inv_N * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)).
Proof.
  intros N Sdim inv_N Phi c s.
  unfold gram_from_Phi.
  transitivity
    (sumN Sdim (fun t => inv_N * (sumN N (fun j => Phi s j * Phi t j) * c t))).
  { apply sumN_ext.
    intros t Ht.
    ring. }
  rewrite sumN_scale_l.
  f_equal.
  transitivity
    (sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t))).
  { apply sumN_ext.
    intros t Ht.
    rewrite <- sumN_scale_r.
    apply sumN_ext.
    intros j Hj.
    ring. }
  rewrite sumN_comm.
  apply sumN_ext.
  intros j Hj.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros t Ht.
  ring.
Qed.

Theorem v0254_step07_causal_saddle_reduction :
  forall (Sdim N M : nat) (KB : KernelBlocks)
         (inv_sN inv_sM B_r gamma kw kpi kmu cw cpi cmu
          yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (Phi Psi : Mat) (Q4 Q4hat : Param4) (s : nat),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    S_collective_pair B_r OP0 L0 = 0 /\
    sumN Sdim (fun t => gram_from_Phi N inv_sN Phi s t * p4_w Q4 t) =
      inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * p4_w Q4 t)) /\
    sumN Sdim (fun t => gram_from_Phi M inv_sM Psi s t * p4_pi Q4 t) =
      inv_sM * sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * p4_pi Q4 t)) /\
    sumN Sdim (fun t => gram_from_Phi M inv_sM Psi s t * p4_mu Q4 t) =
      inv_sM * sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * p4_mu Q4 t)) /\
    sumN Sdim (fun t => gram_from_Phi M inv_sM Psi s t * p4_aux Q4 t) =
      inv_sM * sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * p4_aux Q4 t)).
Proof.
  intros Sdim N M KB inv_sN inv_sM B_r gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R Phi Psi Q4 Q4hat s.
  cbv zeta.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
        yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R
        (mkParam3 (p4_w Q4) (p4_pi Q4) (p4_mu Q4))
        (mkParam3 (p4_w Q4hat) (p4_pi Q4hat) (p4_mu Q4hat))) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - exact (step07_kernel_span_projection N Sdim inv_sN Phi (p4_w Q4) s).
  - exact (step07_kernel_span_projection M Sdim inv_sM Psi (p4_pi Q4) s).
  - exact (step07_kernel_span_projection M Sdim inv_sM Psi (p4_mu Q4) s).
  - exact (step07_kernel_span_projection M Sdim inv_sM Psi (p4_aux Q4) s).
Qed.
