From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_gateaux_action
  (Bbatch Hval Uval Qval dLH dLU dLQ hval rval Fsq t : R) : R :=
  (Bbatch / 4) * ((Hval + t * dLH) ^ 2 - 2 * (Hval + t * dLH) * hval)
  + (Bbatch / 2) * ((Uval + t * dLU) ^ 2 - 2 * (Uval + t * dLU) * rval)
  + (Bbatch / 4) * ((Qval + t * dLQ) ^ 2 - 2 * (Qval + t * dLQ) * Fsq)
  + t * (dLH * Hval + dLU * Uval + dLQ * Qval)
  - t * (dLH * Hval + dLU * Uval + dLQ * Qval).

Definition Step07_gateaux_rhs
  (Bbatch Hval Uval Qval dLH dLU dLQ hval rval Fsq : R) : R :=
  (Bbatch / 2) * dLH * (Hval - hval)
  + Bbatch * dLU * (Uval - rval)
  + (Bbatch / 2) * dLQ * (Qval - Fsq).

Definition Step07_gateaux_quad
  (Bbatch dLH dLU dLQ : R) : R :=
  (Bbatch / 4) * dLH ^ 2 + (Bbatch / 2) * dLU ^ 2 + (Bbatch / 4) * dLQ ^ 2.

Definition Step07_m_mean
  (Mdim Sdim : nat) (b inv_sM : R) (Psi : Mat) (c : Vec) (s : nat) : R :=
  b + sumN Sdim
        (fun t0 => gram_from_Phi Mdim (inv_sM * inv_sM) Psi s t0 * c t0).

Definition Step07_tau
  (Mdim Sdim : nat) (b_pi b_mu inv_sM : R)
  (Psi : Mat) (c_pi c_mu : Vec) (s : nat) : R :=
  Step07_m_mean Mdim Sdim b_mu inv_sM Psi c_mu s
  - Step07_m_mean Mdim Sdim b_pi inv_sM Psi c_pi s.

Definition Step07_pair_star
  (LambdaH LambdaU LambdaQ H U Q : R) : R :=
  - (LambdaH * H) - (LambdaU * U) - (LambdaQ * Q)
  - (1 / 2) * (H + 2 * U + Q).

Lemma Step07_kernel_span_projection :
  forall (Ndim Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN Ndim
      (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim
      (fun t => gram_from_Phi Ndim (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros Ndim Sdim inv_sN Phi c s.
  unfold gram_from_Phi.
  cbn.
  assert (H1 : forall j,
    Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t))
    = inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * c t)))
    by (intro j; ring).
  rewrite (sumN_ext Ndim
    (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * c t)))
    (fun j _ => H1 j)).
  rewrite sumN_scale_l.
  replace (inv_sN * (inv_sN * sumN Ndim
            (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))))
    with ((inv_sN * inv_sN) * sumN Ndim
            (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)))
    by ring.
  assert (H2 :
    sumN Ndim (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
    = sumN Ndim
        (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext; intros j Hj.
    rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)).
    apply sumN_ext; intros t Ht. ring. }
  rewrite H2.
  rewrite sumN_comm.
  assert (H3 : forall t,
    sumN Ndim (fun j => Phi s j * (Phi t j * c t))
    = sumN Ndim (fun j => (Phi s j * Phi t j) * c t)).
  { intro t. apply sumN_ext; intros j Hj. ring. }
  rewrite (sumN_ext Sdim
    (fun t => sumN Ndim (fun j => Phi s j * (Phi t j * c t)))
    (fun t => sumN Ndim (fun j => (Phi s j * Phi t j) * c t))
    (fun t _ => H3 t)).
  assert (H4 : forall t,
    sumN Ndim (fun j => (Phi s j * Phi t j) * c t)
    = (sumN Ndim (fun j => Phi s j * Phi t j)) * c t).
  { intro t. apply sumN_scale_r. }
  rewrite (sumN_ext Sdim
    (fun t => sumN Ndim (fun j => (Phi s j * Phi t j) * c t))
    (fun t => (sumN Ndim (fun j => Phi s j * Phi t j)) * c t)
    (fun t _ => H4 t)).
  rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
    (fun t => (sumN Ndim (fun j => Phi s j * Phi t j)) * c t)).
  apply sumN_ext; intros t Ht. ring.
Qed.

Theorem v0221_step07_causal_saddle_reduction :
  forall (Ndim Mdim Sdim : nat)
         (Bbatch inv_sN inv_sM B_r gamma kw kpi kmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3) (KB : KernelBlocks)
         (Hval Uval Qval dLH dLU dLQ hval rval Fsq t_beta : R)
         (Phi Psi : Mat) (c_w c_pi c_mu : Vec)
         (b_pi b_mu : R),
  Step07_gateaux_action Bbatch Hval Uval Qval dLH dLU dLQ hval rval Fsq t_beta
    = Step07_gateaux_action Bbatch Hval Uval Qval dLH dLU dLQ hval rval Fsq 0
      + t_beta * Step07_gateaux_rhs Bbatch Hval Uval Qval dLH dLU dLQ hval rval Fsq
      + t_beta ^ 2 * Step07_gateaux_quad Bbatch dLH dLU dLQ
  /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
  /\
  (forall s : nat,
    inv_sN * sumN Ndim
      (fun j => Phi s j * (inv_sN * sumN Sdim (fun t0 => Phi t0 j * c_w t0)))
    = sumN Sdim
      (fun t0 => gram_from_Phi Ndim (inv_sN * inv_sN) Phi s t0 * c_w t0))
  /\
  (forall s : nat,
    inv_sM * sumN Mdim
      (fun j => Psi s j * (inv_sM * sumN Sdim (fun t0 => Psi t0 j * c_pi t0)))
    = sumN Sdim
      (fun t0 => gram_from_Phi Mdim (inv_sM * inv_sM) Psi s t0 * c_pi t0))
  /\
  (forall s : nat,
    Step07_tau Mdim Sdim b_pi b_mu inv_sM Psi c_pi c_mu s
    = (b_mu - b_pi)
      + sumN Sdim
          (fun t0 => gram_from_Phi Mdim (inv_sM * inv_sM) Psi s t0 * c_mu t0)
      - sumN Sdim
          (fun t0 => gram_from_Phi Mdim (inv_sM * inv_sM) Psi s t0 * c_pi t0))
  /\
  (forall (Kc : nat) (Uc scale source : Vec),
    (forall i, (i < Kc)%nat -> scale i <> 0) ->
    (forall i, (i < Kc)%nat -> source i = 0) ->
    (forall i, (i < Kc)%nat -> Uc i * scale i = source i) ->
    (forall i, (i < Kc)%nat -> Uc i = 0) /\ 2 * sumN Kc Uc = 0)
  /\
  (forall (LambdaH0 LambdaU0 LambdaQ0 Hstar0 Ustar0 Qstar0 : R),
    LambdaH0 = 0 -> LambdaQ0 = 0 -> Ustar0 = 0 -> Hstar0 + Qstar0 = 0 ->
    Step07_pair_star LambdaH0 LambdaU0 LambdaQ0 Hstar0 Ustar0 Qstar0 = 0).
Proof.
  intros Ndim Mdim Sdim
         Bbatch inv_sN inv_sM B_r gamma kw kpi kmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat KB
         Hval Uval Qval dLH dLU dLQ hval rval Fsq t_beta
         Phi Psi c_w c_pi c_mu
         b_pi b_mu.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold Step07_gateaux_action, Step07_gateaux_rhs, Step07_gateaux_quad.
    field; repeat split; try lra; try nra.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        Ndim Mdim KB B_r inv_sN inv_sM gamma kw kpi kmu
        0 0 0 yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt
        w_R X Xhat) as H16.
    simpl in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intro s. apply Step07_kernel_span_projection.
  - intro s. apply Step07_kernel_span_projection.
  - intro s.
    unfold Step07_tau, Step07_m_mean.
    ring.
  - intros Kc Uc scale source Hscale Hsource Hrel.
    assert (Hpoint : forall i, (i < Kc)%nat -> Uc i = 0).
    { intros i Hi.
      assert (Hnz : scale i <> 0) by (apply Hscale; exact Hi).
      assert (Hmul : Uc i * scale i = 0)
        by (rewrite (Hrel i Hi); exact (Hsource i Hi)).
      destruct (Rmult_integral _ _ Hmul) as [HU0 | Hs0];
        [exact HU0 | exfalso; exact (Hnz Hs0)]. }
    split.
    + exact Hpoint.
    + rewrite (sumN_ext Kc Uc (fun _ : nat => 0)
                 (fun i Hi => Hpoint i Hi)).
      rewrite sumN_zero.
      ring.
  - intros LambdaH0 LambdaU0 LambdaQ0 Hstar0 Ustar0 Qstar0
           HLH HLQ HU HQ.
    rewrite HLH, HLQ, HU.
    unfold Step07_pair_star.
    assert (Hsum : Hstar0 + 2 * 0 + Qstar0 = 0) by lra.
    rewrite Hsum.
    field; repeat split; try lra; try nra.
Qed.
