From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_w (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN S (fun t : nat => Phi t j * c t).

Definition step07_V (N S : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun s : nat => inv_sN * sumN N (fun j : nat => Phi s j * w j).

Lemma step07_kernel_span_aux :
  forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_V N S inv_sN Phi (step07_w N S inv_sN Phi c) s =
    sumN S
      (fun t : nat =>
         gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N S inv_sN Phi c s.
  unfold step07_V, step07_w, gram_from_Phi.
  assert (Hinner :
    sumN N (fun j : nat =>
              Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t)))
    = inv_sN * sumN N (fun j : nat =>
              Phi s j * sumN S (fun t : nat => Phi t j * c t))).
  { rewrite <- (sumN_scale_l N inv_sN
         (fun j : nat =>
            Phi s j * sumN S (fun t : nat => Phi t j * c t))).
    apply sumN_ext.
    intros j Hj.
    ring. }
  rewrite Hinner.
  replace (inv_sN * (inv_sN *
      sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t))))
    with ((inv_sN * inv_sN) *
      sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t))) by ring.
  assert (Hmid :
    sumN N (fun j : nat =>
              Phi s j * sumN S (fun t : nat => Phi t j * c t))
    = sumN S (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { assert (H1 :
      sumN N (fun j : nat =>
                Phi s j * sumN S (fun t : nat => Phi t j * c t))
      = sumN N (fun j : nat =>
          sumN S (fun t : nat => Phi s j * (Phi t j * c t)))).
    { apply sumN_ext.
      intros j Hj.
      symmetry.
      apply sumN_scale_l. }
    rewrite H1.
    rewrite (sumN_comm N S
      (fun j t => Phi s j * (Phi t j * c t))).
    apply sumN_ext.
    intros t Ht.
    rewrite <- (sumN_scale_r N (c t)
      (fun j : nat => Phi s j * Phi t j)).
    apply sumN_ext.
    intros j Hj.
    ring. }
  rewrite Hmid.
  symmetry.
  rewrite <- (sumN_scale_l S (inv_sN * inv_sN)
    (fun t : nat =>
       (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  apply sumN_ext.
  intros t Ht.
  ring.
Qed.

Theorem v0054_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM : R) (Phi Psi : Mat) (c_w c_pi : Vec),
    S_collective_pair B_r
      (zero_U_OP 0 0 0 0 0 0 0 0 0)
      (zero_LQ_LH_Conj 0 0 0 0 0 0) = 0 /\
    (forall s : nat,
       step07_V N S inv_sN Phi (step07_w N S inv_sN Phi c_w) s =
       sumN S
         (fun t : nat =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)) /\
    (forall s : nat,
       step07_V M S inv_sM Psi (step07_w M S inv_sM Psi c_pi) s =
       sumN S
         (fun t : nat =>
            gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_pi t)).
Proof.
  intros N M S KB B_r inv_sN inv_sM Phi Psi c_w c_pi.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - assert (H16 :=
      eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM
        0 0 0 0 0 0 0 0 0 0 0 0
        0 0 0 0 0 0 0 0 0
        0 0 0 0 0 0
        (fun _ : nat => 0)
        (mkParam3 (fun _ : nat => 0)
                  (fun _ : nat => 0)
                  (fun _ : nat => 0))
        (mkParam3 (fun _ : nat => 0)
                  (fun _ : nat => 0)
                  (fun _ : nat => 0))).
    cbn zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    apply step07_kernel_span_aux.
  - intros s.
    apply step07_kernel_span_aux.
Qed.
