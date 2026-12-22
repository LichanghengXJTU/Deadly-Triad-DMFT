From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_w_from_c (Sdim N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN Sdim (fun s : nat => Phi s j * c s).

Definition Step07_Vw_from_c (Sdim N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat =>
    inv_sN * sumN N (fun j : nat => Phi s j * Step07_w_from_c Sdim N inv_sN Phi c j).

Definition Step07_Kphi_from_c (Sdim N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat =>
    sumN Sdim (fun t : nat => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).

Lemma Step07_kernel_span_pointwise :
  forall (Sdim N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    Step07_Vw_from_c Sdim N inv_sN Phi c s =
    Step07_Kphi_from_c Sdim N inv_sN Phi c s.
Proof.
  intros Sdim N inv_sN Phi c s.
  unfold Step07_Vw_from_c, Step07_Kphi_from_c, Step07_w_from_c, gram_from_Phi.
  assert (Hinner :
    sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
    = inv_sN * sumN N (fun j : nat =>
      Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))).
  { rewrite <- (sumN_scale_l N inv_sN
        (fun j : nat => Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))).
    apply sumN_ext.
    intros j Hj.
    ring. }
  rewrite Hinner.
  assert (Hdouble :
    sumN N (fun j : nat =>
      Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))
    = sumN N (fun j : nat =>
      sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t))).
  { apply sumN_ext.
    intros j Hj.
    rewrite <- (sumN_scale_l Sdim (Phi s j)
       (fun t : nat => Phi t j * c t)).
    apply sumN_ext.
    intros t Ht.
    ring. }
  rewrite Hdouble.
  assert (Hcomm :
    sumN N (fun j : nat =>
      sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t))
    = sumN Sdim (fun t : nat =>
      sumN N (fun j : nat => (Phi s j * Phi t j) * c t))).
  { exact (sumN_comm N Sdim (fun j t => (Phi s j * Phi t j) * c t)). }
  rewrite Hcomm.
  assert (Hfactor :
    sumN Sdim (fun t : nat =>
      sumN N (fun j : nat => (Phi s j * Phi t j) * c t))
    = sumN Sdim (fun t : nat =>
      (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext.
    intros t Ht.
    apply (sumN_scale_r N (c t)
      (fun j : nat => Phi s j * Phi t j)). }
  rewrite Hfactor.
  assert (Hrhs :
    sumN Sdim (fun t : nat =>
      ((inv_sN * inv_sN) * sumN N (fun j : nat => Phi s j * Phi t j)) * c t)
    = (inv_sN * inv_sN) *
      sumN Sdim (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
       (fun t : nat =>
         (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
    apply sumN_ext.
    intros t Ht.
    ring. }
  rewrite Hrhs.
  ring.
Qed.

Definition Step07_gateaux_lhs
    (Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq : R) : R :=
  (Bbatch / 2) * dLH * Hobs
  + Bbatch * dLU * Uobs
  + (Bbatch / 2) * dLQ * Qobs
  - ((Bbatch / 4) * dLH * hval
     + (Bbatch / 2) * dLU * rval
     + (Bbatch / 4) * dLQ * Fsq)
  - ((Bbatch / 4) * dLH * hval
     + (Bbatch / 2) * dLU * rval
     + (Bbatch / 4) * dLQ * Fsq).

Definition Step07_gateaux_rhs
    (Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq : R) : R :=
  (Bbatch / 2) * dLH * (Hobs - hval)
  + Bbatch * dLU * (Uobs - rval)
  + (Bbatch / 2) * dLQ * (Qobs - Fsq).

Lemma Step07_gateaux_variational_identity :
  forall (Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq : R),
    Step07_gateaux_lhs Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq =
    Step07_gateaux_rhs Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq.
Proof.
  intros.
  unfold Step07_gateaux_lhs, Step07_gateaux_rhs.
  field; repeat split; try lra; try nra.
Qed.

Theorem v0022_step07_causal_saddle_reduction :
  forall
    (Sdim N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec)
    (Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq : R),
      Step07_gateaux_lhs Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq =
        Step07_gateaux_rhs Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq
      /\ (forall s : nat,
           Step07_Vw_from_c Sdim N inv_sN Phi c s =
           Step07_Kphi_from_c Sdim N inv_sN Phi c s)
      /\ S_collective_pair B_r
           (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
           (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0.
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply Step07_gateaux_variational_identity.
  - intros s.
    apply Step07_kernel_span_pointwise.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
Qed.
