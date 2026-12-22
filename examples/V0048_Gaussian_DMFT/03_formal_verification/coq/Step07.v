From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_w_from_coeff (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN Sdim (fun t : nat => Phi t j * c t).

Definition step07_projection_Phi (N : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun s : nat => inv_sN * sumN N (fun j : nat => Phi s j * w j).

Lemma step07_kernel_span_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_projection_Phi N inv_sN Phi
      (step07_w_from_coeff N Sdim inv_sN Phi c) s =
    sumN Sdim
      (fun t : nat => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N Sdim inv_sN Phi c s.
  unfold step07_projection_Phi, step07_w_from_coeff, gram_from_Phi.
  assert (Hstep1 :
    sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t))) =
    sumN N (fun j : nat =>
      inv_sN * (Phi s j * sumN Sdim (fun t : nat => Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hstep1.
  rewrite sumN_scale_l.
  assert (Hstep2 :
    sumN N (fun j : nat =>
      Phi s j * sumN Sdim (fun t : nat => Phi t j * c t)) =
    sumN N (fun j : nat =>
      sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
  rewrite Hstep2.
  rewrite sumN_comm.
  assert (Hstep3 :
    sumN Sdim (fun t : nat =>
      sumN N (fun j : nat => Phi s j * (Phi t j * c t))) =
    sumN Sdim (fun t : nat =>
      (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext. intros t Ht.
    assert (Hinner :
      sumN N (fun j : nat => Phi s j * (Phi t j * c t)) =
      sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hinner.
    apply sumN_scale_r. }
  rewrite Hstep3.
  assert (Hrhs :
    sumN Sdim (fun t : nat =>
      ((inv_sN * inv_sN) * sumN N (fun j : nat => Phi s j * Phi t j)) * c t) =
    (inv_sN * inv_sN) *
      sumN Sdim (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { assert (Hext :
      sumN Sdim (fun t : nat =>
        ((inv_sN * inv_sN) * sumN N (fun j : nat => Phi s j * Phi t j)) * c t) =
      sumN Sdim (fun t : nat =>
        (inv_sN * inv_sN) *
          ((sumN N (fun j : nat => Phi s j * Phi t j)) * c t))).
    { apply sumN_ext. intros t Ht. ring. }
    rewrite Hext.
    apply sumN_scale_l. }
  rewrite Hrhs.
  ring.
Qed.

Theorem v0048_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
     yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w c_pi : Vec),
    (forall s : nat,
      step07_projection_Phi N inv_sN Phi
        (step07_w_from_coeff N Sdim inv_sN Phi c_w) s =
      sumN Sdim
        (fun t : nat =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)) /\
    (forall s : nat,
      step07_projection_Phi M inv_sM Psi
        (step07_w_from_coeff M Sdim inv_sM Psi c_pi) s =
      sumN Sdim
        (fun t : nat =>
          gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_pi t)) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0.
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi Psi c_w c_pi.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply step07_kernel_span_projection.
  - apply step07_kernel_span_projection.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    simpl in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
Qed.
