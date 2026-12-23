From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_pair_action
  (Bbatch L_H L_U L_Q H U Q : R) : R :=
  Bbatch * (L_H * H + L_U * U + L_Q * Q).

Theorem Step07_kernel_span_projection :
  forall (N Sdim : nat) (invN : R) (Phi : Mat) (c : Vec) (s : nat),
    sumN N (fun j => invN * Phi s j * (invN * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim
        (fun t => gram_from_Phi N (invN * invN) Phi s t * c t).
Proof.
  intros N Sdim invN Phi c s.
  unfold gram_from_Phi.
  assert (Hinner :
    sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
    = sumN Sdim
        (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
  { transitivity
      (sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
    - apply sumN_ext. intros j Hj.
      symmetry. apply sumN_scale_l.
    - rewrite sumN_comm.
      apply sumN_ext. intros t Ht.
      rewrite <- sumN_scale_r.
      apply sumN_ext. intros j Hj. ring.
  }
  transitivity
    (sumN N
      (fun j => (invN * invN) *
        (Phi s j * sumN Sdim (fun t => Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite sumN_scale_l.
  rewrite Hinner.
  transitivity
    (sumN Sdim
      (fun t => (invN * invN) *
        ((sumN N (fun j => Phi s j * Phi t j)) * c t))).
  - symmetry. apply sumN_scale_l.
  - apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0214_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
     yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X3 Xhat3 : Param3)
    (X4 : Param4) (Phi Psi : Mat)
    (LHstar LUstar LQstar Hstar Ustar Qstar : R),
    (LHstar = 0 -> LUstar = 0 -> LQstar = 0 ->
       Step07_pair_action B_r LHstar LUstar LQstar Hstar Ustar Qstar = 0)
    /\ S_collective_pair B_r
          (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
          (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ (forall s : nat,
          sumN N (fun j => inv_sN * Phi s j *
            (inv_sN * sumN Sdim (fun t => Phi t j * (p4_w X4) t)))
          = sumN Sdim
              (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t
                          * (p4_w X4) t))
    /\ (forall s : nat,
          sumN M (fun j => inv_sM * Psi s j *
            (inv_sM * sumN Sdim (fun t => Psi t j * (p4_pi X4) t)))
          = sumN Sdim
              (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t
                          * (p4_pi X4) t))
    /\ (forall s : nat,
          sumN M (fun j => inv_sM * Psi s j *
            (inv_sM * sumN Sdim (fun t => Psi t j * (p4_mu X4) t)))
          = sumN Sdim
              (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t
                          * (p4_mu X4) t))
    /\ (forall s : nat,
          sumN M (fun j => inv_sM * Psi s j *
            (inv_sM * sumN Sdim (fun t => Psi t j * (p4_aux X4) t)))
          = sumN Sdim
              (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t
                          * (p4_aux X4) t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X3 Xhat3 X4 Phi Psi
         LHstar LUstar LQstar Hstar Ustar Qstar.
  repeat match goal with |- _ /\ _ => split end.
  - intros HLH HLU HLQ.
    unfold Step07_pair_action.
    rewrite HLH, HLU, HLQ.
    ring.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X3 Xhat3) as H16.
    cbv zeta in H16.
    destruct H16 as [Htraj [Hpair Hac]].
    exact Hpair.
  - intros s.
    exact (Step07_kernel_span_projection N Sdim inv_sN Phi (p4_w X4) s).
  - intros s.
    exact (Step07_kernel_span_projection M Sdim inv_sM Psi (p4_pi X4) s).
  - intros s.
    exact (Step07_kernel_span_projection M Sdim inv_sM Psi (p4_mu X4) s).
  - intros s.
    exact (Step07_kernel_span_projection M Sdim inv_sM Psi (p4_aux X4) s).
Qed.
