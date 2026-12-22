From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_v0107_kernel_span_pointwise :
  forall (D N : nat) (inv : R) (Phi : Mat) (c : Vec) (s : nat),
    inv * sumN N (fun j => Phi s j * (inv * sumN D (fun t => Phi t j * c t)))
    = sumN D (fun t => gram_from_Phi N (inv * inv) Phi s t * c t).
Proof.
  intros D N inv Phi c s.
  unfold gram_from_Phi.
  assert (Hsum1 :
    sumN N (fun j => Phi s j * (inv * sumN D (fun t => Phi t j * c t)))
    = sumN N (fun j => inv * (Phi s j * sumN D (fun t => Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hsum1.
  rewrite sumN_scale_l.
  assert (Hinner :
    sumN N (fun j => Phi s j * sumN D (fun t => Phi t j * c t))
    = sumN D (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
  { assert (Heqj : forall j,
       Phi s j * sumN D (fun t => Phi t j * c t)
       = sumN D (fun t => Phi s j * (Phi t j * c t))).
    { intros j. symmetry. apply sumN_scale_l. }
    rewrite (sumN_ext N
      (fun j => Phi s j * sumN D (fun t => Phi t j * c t))
      (fun j => sumN D (fun t => Phi s j * (Phi t j * c t)))
      (fun j Hj => Heqj j)).
    apply sumN_comm. }
  rewrite Hinner.
  assert (Hfactor : forall t,
      sumN N (fun j => Phi s j * (Phi t j * c t))
      = sumN N (fun j => Phi s j * Phi t j) * c t).
  { intros t.
    assert (Heqj : forall j,
        Phi s j * (Phi t j * c t) = (Phi s j * Phi t j) * c t).
    { intros j. ring. }
    rewrite (sumN_ext N
      (fun j => Phi s j * (Phi t j * c t))
      (fun j => (Phi s j * Phi t j) * c t)
      (fun j Hj => Heqj j)).
    apply sumN_scale_r. }
  rewrite (sumN_ext D
    (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))
    (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)
    (fun t Ht => Hfactor t)).
  assert (Hassoc : forall t,
      (inv * inv * sumN N (fun j => Phi s j * Phi t j)) * c t
      = (inv * inv) * ((sumN N (fun j => Phi s j * Phi t j)) * c t)).
  { intros t. ring. }
  rewrite (sumN_ext D
    (fun t => (inv * inv * sumN N (fun j => Phi s j * Phi t j)) * c t)
    (fun t => (inv * inv) * ((sumN N (fun j => Phi s j * Phi t j)) * c t))
    (fun t Ht => Hassoc t)).
  rewrite sumN_scale_l.
  ring.
Qed.

Theorem v0107_step07_causal_saddle_reduction :
  forall (Sdim N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param4)
    (Phi Psi : Mat) (cwv cpiv cetav : Vec),
    (forall s, (s < Sdim)%nat ->
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cwv t)))
      = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cwv t))
    /\
    (forall s, (s < Sdim)%nat ->
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cpiv t)))
      = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpiv t))
    /\
    (forall s, (s < Sdim)%nat ->
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cetav t)))
      = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cetav t))
    /\
    S_traj_single_exponent cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0.
Proof.
  intros Sdim N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi Psi cwv cpiv cetav.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R
      (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
      (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat)))
    as [Htraj [Hpair Hac]].
  repeat match goal with |- _ /\ _ => split end.
  - intros s Hs.
    apply Step07_v0107_kernel_span_pointwise.
  - intros s Hs.
    apply Step07_v0107_kernel_span_pointwise.
  - intros s Hs.
    apply Step07_v0107_kernel_span_pointwise.
  - exact Htraj.
  - exact Hpair.
Qed.
