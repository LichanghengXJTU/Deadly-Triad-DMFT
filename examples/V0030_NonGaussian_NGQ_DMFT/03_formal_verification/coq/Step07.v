From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0030_ngq_step07_kernel_span_projection :
  forall (N M : nat) (inv_sN : R) (Phi : Mat) (c : Vec),
    (forall i j : nat, Phi i j = Phi j i) ->
    sumN M (fun a =>
      sumN M (fun b =>
        c a * gram_from_Phi N (inv_sN * inv_sN) Phi a b * c b))
    =
    (inv_sN * inv_sN) *
      sumN N (fun n =>
        sumN M (fun a =>
          sumN M (fun b =>
            Phi n a * c a * Phi n b * c b))).
Proof.
  intros N M inv_sN Phi c Hsym.
  set (inv2 := inv_sN * inv_sN).
  assert (Hg : forall a b : nat,
    gram_from_Phi N inv2 Phi a b =
      inv2 * sumN N (fun n => Phi n a * Phi n b)).
  { intros a b.
    unfold gram_from_Phi.
    first [
      reflexivity
    | ring
    | (apply Rmult_eq_compat_l;
       apply sumN_ext; intros n Hn;
       try reflexivity;
       rewrite (Hsym a n), (Hsym b n); reflexivity)
    | (rewrite (Rmult_comm inv2
          (sumN N (fun n => Phi n a * Phi n b)));
       apply Rmult_eq_compat_r;
       apply sumN_ext; intros n Hn;
       try reflexivity;
       rewrite (Hsym a n), (Hsym b n); reflexivity)
    ]. }

  assert (HL1 :
    sumN M (fun a =>
      sumN M (fun b =>
        c a * gram_from_Phi N inv2 Phi a b * c b))
    =
    sumN M (fun a =>
      sumN M (fun b =>
        c a * (inv2 * sumN N (fun n => Phi n a * Phi n b)) * c b))).
  { apply sumN_ext; intros a Ha.
    apply sumN_ext; intros b Hb.
    rewrite (Hg a b).
    reflexivity. }
  rewrite HL1.

  assert (HL2 :
    sumN M (fun a =>
      sumN M (fun b =>
        c a * (inv2 * sumN N (fun n => Phi n a * Phi n b)) * c b))
    =
    inv2 * sumN M (fun a =>
      sumN M (fun b =>
        c a * sumN N (fun n => Phi n a * Phi n b) * c b))).
  { transitivity
      (sumN M (fun a =>
        sumN M (fun b =>
          inv2 *
            (c a * sumN N (fun n => Phi n a * Phi n b) * c b)))).
    - apply sumN_ext; intros a Ha.
      apply sumN_ext; intros b Hb.
      ring.
    - transitivity
        (sumN M (fun a =>
          inv2 * sumN M (fun b =>
            c a * sumN N (fun n => Phi n a * Phi n b) * c b))).
      + apply sumN_ext; intros a Ha.
        apply sumN_scale_l.
      + apply sumN_scale_l. }
  rewrite HL2.

  assert (Hfix : forall a b : nat,
    c a * sumN N (fun n => Phi n a * Phi n b) * c b =
    sumN N (fun n => Phi n a * c a * Phi n b * c b)).
  { intros a b.
    replace (c a * sumN N (fun n => Phi n a * Phi n b) * c b)
      with (c a *
        (sumN N (fun n => Phi n a * Phi n b) * c b)) by ring.
    rewrite <- (sumN_scale_r N (c b)
      (fun n => Phi n a * Phi n b)).
    rewrite <- (sumN_scale_l N (c a)
      (fun n => (Phi n a * Phi n b) * c b)).
    apply sumN_ext; intros n Hn.
    ring. }

  assert (HC1 :
    sumN M (fun a =>
      sumN M (fun b =>
        c a * sumN N (fun n => Phi n a * Phi n b) * c b))
    =
    sumN M (fun a =>
      sumN M (fun b =>
        sumN N (fun n => Phi n a * c a * Phi n b * c b)))).
  { apply sumN_ext; intros a Ha.
    apply sumN_ext; intros b Hb.
    apply Hfix. }
  rewrite HC1.

  assert (HC2 :
    sumN M (fun a =>
      sumN M (fun b =>
        sumN N (fun n => Phi n a * c a * Phi n b * c b)))
    =
    sumN M (fun a =>
      sumN N (fun n =>
        sumN M (fun b => Phi n a * c a * Phi n b * c b)))).
  { apply sumN_ext; intros a Ha.
    apply sumN_comm. }
  rewrite HC2.

  rewrite (sumN_comm M N
    (fun a n => sumN M (fun b => Phi n a * c a * Phi n b * c b))).
  reflexivity.
Qed.
