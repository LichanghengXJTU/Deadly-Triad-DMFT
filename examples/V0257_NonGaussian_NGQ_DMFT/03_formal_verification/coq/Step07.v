From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0257_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) (j : nat),
    inv_sN * sumN N
      (fun k : nat =>
         Phi j k * (inv_sN * sumN S_cnt (fun i : nat => Phi i k * cw i)))
    = sumN S_cnt
      (fun i : nat =>
         gram_from_Phi N (inv_sN * inv_sN) Phi j i * cw i).
Proof.
  intros N S_cnt inv_sN Phi cw j.
  unfold gram_from_Phi; cbv beta.
  transitivity ((inv_sN * inv_sN) *
    sumN S_cnt (fun i : nat =>
      sumN N (fun k : nat => Phi j k * Phi i k) * cw i)).
  - assert (H1 : forall k : nat, (k < N)%nat ->
      Phi j k * (inv_sN * sumN S_cnt (fun i : nat => Phi i k * cw i)) =
      inv_sN * (Phi j k * sumN S_cnt (fun i : nat => Phi i k * cw i))).
    { intros k Hk. ring. }
    rewrite (sumN_ext N
      (fun k : nat => Phi j k * (inv_sN * sumN S_cnt (fun i : nat => Phi i k * cw i)))
      (fun k : nat => inv_sN * (Phi j k * sumN S_cnt (fun i : nat => Phi i k * cw i)))
      H1).
    rewrite (sumN_scale_l N inv_sN
      (fun k : nat => Phi j k * sumN S_cnt (fun i : nat => Phi i k * cw i))).
    replace
      (inv_sN *
        (inv_sN * sumN N
          (fun k : nat => Phi j k * sumN S_cnt (fun i : nat => Phi i k * cw i))))
      with
      ((inv_sN * inv_sN) *
        sumN N
          (fun k : nat => Phi j k * sumN S_cnt (fun i : nat => Phi i k * cw i)))
      by ring.
    apply (f_equal (fun x : R => (inv_sN * inv_sN) * x)).
    assert (H_sum :
      sumN N
        (fun k : nat => Phi j k * sumN S_cnt (fun i : nat => Phi i k * cw i))
      = sumN S_cnt
        (fun i : nat => sumN N (fun k : nat => Phi j k * Phi i k) * cw i)).
    {
      assert (H2 : forall k : nat, (k < N)%nat ->
        Phi j k * sumN S_cnt (fun i : nat => Phi i k * cw i) =
        sumN S_cnt (fun i : nat => Phi j k * (Phi i k * cw i))).
      { intros k Hk. symmetry. apply sumN_scale_l. }
      rewrite (sumN_ext N
        (fun k : nat => Phi j k * sumN S_cnt (fun i : nat => Phi i k * cw i))
        (fun k : nat => sumN S_cnt (fun i : nat => Phi j k * (Phi i k * cw i)))
        H2).
      rewrite sumN_comm.
      apply sumN_ext; intros i Hi.
      assert (H3 : forall k : nat, (k < N)%nat ->
        Phi j k * (Phi i k * cw i) = (Phi j k * Phi i k) * cw i).
      { intros k Hk. ring. }
      rewrite (sumN_ext N
        (fun k : nat => Phi j k * (Phi i k * cw i))
        (fun k : nat => (Phi j k * Phi i k) * cw i)
        H3).
      rewrite (sumN_scale_r N (cw i) (fun k : nat => Phi j k * Phi i k)).
      reflexivity.
    }
    exact H_sum.
  - assert (H4 :
      sumN S_cnt
        (fun i : nat =>
          (inv_sN * inv_sN) * sumN N (fun k : nat => Phi j k * Phi i k) * cw i)
      = (inv_sN * inv_sN) *
        sumN S_cnt
          (fun i : nat =>
            sumN N (fun k : nat => Phi j k * Phi i k) * cw i)).
    {
      assert (H4a : forall i : nat, (i < S_cnt)%nat ->
        (inv_sN * inv_sN) * sumN N (fun k : nat => Phi j k * Phi i k) * cw i
        = (inv_sN * inv_sN) *
          (sumN N (fun k : nat => Phi j k * Phi i k) * cw i)).
      { intros i Hi. ring. }
      rewrite (sumN_ext S_cnt
        (fun i : nat =>
          (inv_sN * inv_sN) * sumN N (fun k : nat => Phi j k * Phi i k) * cw i)
        (fun i : nat =>
          (inv_sN * inv_sN) *
          (sumN N (fun k : nat => Phi j k * Phi i k) * cw i))
        H4a).
      rewrite (sumN_scale_l S_cnt (inv_sN * inv_sN)
        (fun i : nat =>
          sumN N (fun k : nat => Phi j k * Phi i k) * cw i)).
      reflexivity.
    }
    symmetry; exact H4.
Qed.
