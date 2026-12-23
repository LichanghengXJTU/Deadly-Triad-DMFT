From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_embed (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN S (fun t : nat => Phi t j * c t).

Definition step07_proj (S N : nat) (inv_sN : R) (Phi : Mat) (v : Vec) : Vec :=
  fun s : nat => inv_sN * sumN N (fun j : nat => Phi s j * v j).

Definition step07_span (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat => sumN S (fun t : nat =>
    gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).

Lemma step07_kernel_projection (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) :
  forall s : nat,
    step07_proj S N inv_sN Phi (step07_embed S N inv_sN Phi c) s =
    step07_span S N inv_sN Phi c s.
Proof.
  intros s.
  unfold step07_proj, step07_embed, step07_span, gram_from_Phi.
  assert (Hext :
    sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t)))
    = sumN N (fun j : nat =>
      inv_sN * sumN S (fun t : nat => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext. intros j Hj.
    rewrite (sumN_scale_l S (Phi s j) (fun t : nat => Phi t j * c t)).
    ring. }
  rewrite Hext.
  rewrite (sumN_scale_l N inv_sN
    (fun j : nat => sumN S (fun t : nat => Phi s j * (Phi t j * c t)))).
  rewrite (sumN_comm N S
    (fun j t : nat => Phi s j * (Phi t j * c t))).
  assert (Hinner : forall t : nat,
    sumN N (fun j : nat => Phi s j * (Phi t j * c t))
    = (sumN N (fun j : nat => Phi s j * Phi t j)) * c t).
  { intros t.
    rewrite <- (sumN_scale_r N (c t) (fun j : nat => Phi s j * Phi t j)).
    apply sumN_ext. intros j Hj. ring. }
  assert (Hsum :
    sumN S (fun t : nat => sumN N (fun j : nat => Phi s j * (Phi t j * c t)))
    = sumN S (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext. intros t Ht. apply Hinner. }
  rewrite Hsum.
  replace (inv_sN * (inv_sN *
    sumN S (fun t : nat =>
      (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)))
    with ((inv_sN * inv_sN) *
      sumN S (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t))
    by ring.
  rewrite <- (sumN_scale_l S (inv_sN * inv_sN)
    (fun t : nat =>
      (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0155_step07_causal_saddle_reduction
  (N M Sstate : nat) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R) (w_R : Vec) (X Xhat : Param3)
  (Phi Psi : Mat) (cw_vec cpi_vec cmu_vec : Vec) :
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  ((forall s : nat,
      step07_proj Sstate N inv_sN Phi
        (step07_embed Sstate N inv_sN Phi cw_vec) s =
      step07_span Sstate N inv_sN Phi cw_vec s) /\
   ((forall s : nat,
      step07_proj Sstate M inv_sM Psi
        (step07_embed Sstate M inv_sM Psi cpi_vec) s =
      step07_span Sstate M inv_sM Psi cpi_vec s) /\
    (forall s : nat,
      step07_proj Sstate M inv_sM Psi
        (step07_embed Sstate M inv_sM Psi cmu_vec) s =
      step07_span Sstate M inv_sM Psi cmu_vec s))).
Proof.
  intros.
  split.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbn zeta in H16.
    destruct H16 as [H_traj [H_pair H_AC]].
    cbn zeta in H_pair.
    exact H_pair.
  - split.
    + intro s. exact (step07_kernel_projection Sstate N inv_sN Phi cw_vec s).
    + split.
      * intro s. exact (step07_kernel_projection Sstate M inv_sM Psi cpi_vec s).
      * intro s. exact (step07_kernel_projection Sstate M inv_sM Psi cmu_vec s).
Qed.
