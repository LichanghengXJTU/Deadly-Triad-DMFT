From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_w_from_coeff (N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun t => inv_sN * sumN N (fun j => Phi j t * c j).

Definition step07_V_from_w (N : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun t => Phi s t * w t).

Definition step07_K_apply (N : nat) (inv_N : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s => sumN N (fun t => gram_from_Phi N inv_N Phi s t * c t).

Lemma step07_kernel_span_projection :
  forall (N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_V_from_w N inv_sN Phi (step07_w_from_coeff N inv_sN Phi c) s =
    step07_K_apply N (inv_sN * inv_sN) Phi c s.
Proof.
  intros N inv_sN Phi c s.
  unfold step07_V_from_w, step07_w_from_coeff, step07_K_apply, gram_from_Phi.
  assert (HL :
    inv_sN * sumN N (fun t => Phi s t * (inv_sN * sumN N (fun j => Phi j t * c j)))
    = (inv_sN * inv_sN) *
      sumN N (fun t => sumN N (fun j => Phi s t * (Phi j t * c j)))).
  { assert (Hinner :
      sumN N (fun t => Phi s t * (inv_sN * sumN N (fun j => Phi j t * c j)))
      = inv_sN * sumN N (fun t => Phi s t * sumN N (fun j => Phi j t * c j))).
    { transitivity
        (sumN N (fun t => inv_sN * (Phi s t * sumN N (fun j => Phi j t * c j)))).
      - apply sumN_ext. intros t Ht. ring.
      - apply sumN_scale_l. }
    rewrite Hinner.
    assert (Hexp :
      sumN N (fun t => Phi s t * sumN N (fun j => Phi j t * c j))
      = sumN N (fun t => sumN N (fun j => Phi s t * (Phi j t * c j)))).
    { apply sumN_ext. intros t Ht.
      symmetry. apply sumN_scale_l. }
    rewrite Hexp.
    ring. }
  assert (HR :
    sumN N (fun t => (inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi t j)) * c t)
    = (inv_sN * inv_sN) *
      sumN N (fun t => sumN N (fun j => Phi s j * Phi t j * c t))).
  { transitivity
      (sumN N (fun t => (inv_sN * inv_sN) *
        ((sumN N (fun j => Phi s j * Phi t j)) * c t))).
    - apply sumN_ext. intros t Ht. ring.
    - rewrite sumN_scale_l. f_equal.
      apply sumN_ext. intros t Ht.
      symmetry. apply sumN_scale_r. }
  assert (HS :
    sumN N (fun t => sumN N (fun j => Phi s t * (Phi j t * c j)))
    = sumN N (fun t => sumN N (fun j => Phi s j * Phi t j * c t))).
  { rewrite (sumN_comm N N (fun t j => Phi s t * (Phi j t * c j))).
    apply sumN_ext. intros u Hu.
    apply sumN_ext. intros v Hv.
    ring. }
  rewrite HL, HR, HS.
  reflexivity.
Qed.

Theorem v0011_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w c_pi : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    step07_V_from_w N inv_sN Phi (step07_w_from_coeff N inv_sN Phi c_w) s =
      step07_K_apply N (inv_sN * inv_sN) Phi c_w s /\
    step07_V_from_w M inv_sM Psi (step07_w_from_coeff M inv_sM Psi c_pi) s =
      step07_K_apply M (inv_sM * inv_sM) Psi c_pi s.
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi Psi c_w c_pi s.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbn zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - apply step07_kernel_span_projection.
  - apply step07_kernel_span_projection.
Qed.
