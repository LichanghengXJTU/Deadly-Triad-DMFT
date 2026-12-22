From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_saddle_action_t
    (B LH0 dLH LU0 dLU LQ0 dLQ Hf Uf Qf hval rval Fsq t : R) : R :=
  (B / 2) * ((LH0 + t * dLH) * Hf) +
  B * ((LU0 + t * dLU) * Uf) +
  (B / 2) * ((LQ0 + t * dLQ) * Qf) -
  (B / 2) * ((LH0 + t * dLH) * hval) -
  B * ((LU0 + t * dLU) * rval) -
  (B / 2) * ((LQ0 + t * dLQ) * Fsq).

Definition step07_saddle_gateaux_rhs
    (B dLH dLU dLQ Hf Uf Qf hval rval Fsq : R) : R :=
  (B / 2) * (dLH * (Hf - hval)) +
  B * (dLU * (Uf - rval)) +
  (B / 2) * (dLQ * (Qf - Fsq)).

Theorem v0084_step07_causal_saddle_reduction :
  forall (N : nat) (inv_sN : R) (Phi : Mat) (cw : Vec)
         (KB : KernelBlocks) (B_r : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R),
  (forall s : nat,
      inv_sN * sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN N (fun r : nat => Phi r j * cw r)))
      = sumN N (fun r : nat =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s r * cw r))
  /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
  /\
  (forall (B LH0 dLH LU0 dLU LQ0 dLQ
           Hf Uf Qf hval rval Fsq t : R),
      step07_saddle_action_t B LH0 dLH LU0 dLU LQ0 dLQ
        Hf Uf Qf hval rval Fsq t
      =
      step07_saddle_action_t B LH0 dLH LU0 dLU LQ0 dLQ
        Hf Uf Qf hval rval Fsq 0
      + t * step07_saddle_gateaux_rhs B dLH dLU dLQ
              Hf Uf Qf hval rval Fsq).
Proof.
  intros N inv_sN Phi cw KB B_r
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - intros s.
    unfold gram_from_Phi.
    assert (Hrew :
      sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN N (fun r : nat => Phi r j * cw r)))
      = inv_sN * sumN N (fun j : nat =>
          Phi s j * sumN N (fun r : nat => Phi r j * cw r))).
    { transitivity (sumN N (fun j : nat =>
          inv_sN * (Phi s j * sumN N (fun r : nat => Phi r j * cw r)))).
      - apply sumN_ext. intros j Hj. ring.
      - apply sumN_scale_l. }
    rewrite Hrew.
    assert (Hcore :
      sumN N (fun j : nat =>
        Phi s j * sumN N (fun r : nat => Phi r j * cw r))
      = sumN N (fun r : nat =>
          sumN N (fun j : nat => Phi s j * Phi r j) * cw r)).
    { transitivity (sumN N (fun j : nat =>
          sumN N (fun r : nat => Phi s j * (Phi r j * cw r)))).
      - apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l.
      - rewrite (sumN_comm N N
            (fun j r : nat => Phi s j * (Phi r j * cw r))).
        apply sumN_ext. intros r Hr.
        transitivity (sumN N (fun j : nat =>
          (Phi s j * Phi r j) * cw r)).
        + apply sumN_ext. intros j Hj. ring.
        + apply sumN_scale_r. }
    rewrite Hcore.
    transitivity ((inv_sN * inv_sN) *
      sumN N (fun r : nat =>
        sumN N (fun j : nat => Phi s j * Phi r j) * cw r)).
    { ring. }
    rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
      (fun r : nat =>
        sumN N (fun j : nat => Phi s j * Phi r j) * cw r)).
    apply sumN_ext. intros r Hr. ring.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N 0 KB B_r
        0 0 0 0 0 0 0 0 0 0 0 0 0 0
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt
        (fun _ : nat => 0)
        (mkParam3 (fun _ : nat => 0) (fun _ : nat => 0) (fun _ : nat => 0))
        (mkParam3 (fun _ : nat => 0) (fun _ : nat => 0) (fun _ : nat => 0)))
      as H16.
    destruct H16 as [Htraj [Hpair HAC]].
    exact Hpair.
  - intros B LH0 dLH LU0 dLU LQ0 dLQ
           Hf Uf Qf hval rval Fsq t.
    unfold step07_saddle_action_t, step07_saddle_gateaux_rhs.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
