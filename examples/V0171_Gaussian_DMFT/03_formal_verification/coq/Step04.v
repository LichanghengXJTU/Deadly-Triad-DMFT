From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_delta (a b : nat) : R :=
  if Nat.eqb a b then 1 else 0.

Lemma step04_double_sum_dot_square :
  forall (P D : nat) (J : nat -> Vec),
    sumN P (fun a => sumN P (fun b => dot D (J a) (J b))) =
    sumN D (fun j => (sumN P (fun a => J a j)) ^ 2).
Proof.
  intros P D J.
  transitivity
    (sumN P (fun a => sumN D (fun j => sumN P (fun b => J a j * J b j)))).
  { apply sumN_ext. intros a Ha.
    unfold dot.
    apply sumN_comm. }
  transitivity
    (sumN D (fun j => sumN P (fun a => sumN P (fun b => J a j * J b j)))).
  { apply sumN_comm. }
  apply sumN_ext. intros j Hj.
  transitivity (sumN P (fun a => J a j * sumN P (fun b => J b j))).
  { apply sumN_ext. intros a Ha.
    apply sumN_scale_l. }
  rewrite sumN_scale_r.
  ring.
Qed.

Lemma step04_double_sum_weighted_dot_square :
  forall (P D : nat) (X : nat -> R) (J : nat -> Vec),
    sumN P (fun a => sumN P (fun b => (X a * X b) * dot D (J a) (J b))) =
    sumN D (fun j => (sumN P (fun a => X a * J a j)) ^ 2).
Proof.
  intros P D X J.
  transitivity
    (sumN P (fun a => sumN P (fun b =>
      sumN D (fun j => (X a * X b) * (J a j * J b j))))).
  { apply sumN_ext. intros a Ha. apply sumN_ext. intros b Hb.
    unfold dot.
    symmetry. apply sumN_scale_l. }
  transitivity
    (sumN P (fun a => sumN D (fun j =>
      sumN P (fun b => (X a * X b) * (J a j * J b j))))).
  { apply sumN_ext. intros a Ha.
    apply sumN_comm. }
  transitivity
    (sumN D (fun j => sumN P (fun a =>
      sumN P (fun b => (X a * X b) * (J a j * J b j))))).
  { apply sumN_comm. }
  apply sumN_ext. intros j Hj.
  transitivity
    (sumN P (fun a => sumN P (fun b =>
      (X a * J a j) * (X b * J b j)))).
  { apply sumN_ext. intros a Ha. apply sumN_ext. intros b Hb.
    ring. }
  transitivity
    (sumN P (fun a => (X a * J a j) * sumN P (fun b => X b * J b j))).
  { apply sumN_ext. intros a Ha.
    apply sumN_scale_l. }
  rewrite sumN_scale_r.
  ring.
Qed.

Lemma step04_sum_kernel_expansion :
  forall (P D : nat) (X : nat -> R) (U : nat -> nat) (J : nat -> Vec),
  sumN P (fun a => sumN P (fun b =>
      (1 + X a * X b + step04_delta (U a) (U b)) * dot D (J a) (J b)))
  =
  sumN D (fun j => (sumN P (fun a => J a j)) ^ 2)
  + sumN D (fun j => (sumN P (fun a => X a * J a j)) ^ 2)
  + sumN P (fun a => sumN P (fun b =>
      step04_delta (U a) (U b) * dot D (J a) (J b))).
Proof.
  intros P D X U J.
  assert (Hinner : forall a : nat,
      sumN P (fun b =>
        (1 + X a * X b + step04_delta (U a) (U b)) * dot D (J a) (J b))
      =
      sumN P (fun b => dot D (J a) (J b))
      + sumN P (fun b => (X a * X b) * dot D (J a) (J b))
      + sumN P (fun b => step04_delta (U a) (U b) * dot D (J a) (J b))).
  { intros a.
    rewrite <- sumN_plus.
    rewrite <- sumN_plus.
    apply sumN_ext; intros b Hb; ring. }
  transitivity
    (sumN P (fun a =>
       sumN P (fun b => dot D (J a) (J b))
       + sumN P (fun b => (X a * X b) * dot D (J a) (J b))
       + sumN P (fun b => step04_delta (U a) (U b) * dot D (J a) (J b)))).
  { apply sumN_ext; intros a Ha; exact (Hinner a). }
  rewrite sumN_plus.
  rewrite sumN_plus.
  rewrite step04_double_sum_dot_square.
  rewrite step04_double_sum_weighted_dot_square.
  ring.
Qed.

Theorem v0171_step04_gaussian_bilinear_expansion :
  forall (P D : nat) (X : nat -> R) (U : nat -> nat)
         (Jphi Jpsi : nat -> Vec),
    (- (1 / 2)) *
      sumN P (fun a => sumN P (fun b =>
        (1 + X a * X b + step04_delta (U a) (U b)) *
          (dot D (Jphi a) (Jphi b) + dot D (Jpsi a) (Jpsi b))))
    =
    (- (1 / 2)) *
      ( (sumN D (fun j => (sumN P (fun a => Jphi a j)) ^ 2)
         + sumN D (fun j => (sumN P (fun a => X a * Jphi a j)) ^ 2)
         + sumN P (fun a => sumN P (fun b =>
             step04_delta (U a) (U b) * dot D (Jphi a) (Jphi b))))
        + (sumN D (fun j => (sumN P (fun a => Jpsi a j)) ^ 2)
           + sumN D (fun j => (sumN P (fun a => X a * Jpsi a j)) ^ 2)
           + sumN P (fun a => sumN P (fun b =>
               step04_delta (U a) (U b) * dot D (Jpsi a) (Jpsi b)))) ).
Proof.
  intros P D X U Jphi Jpsi.
  pose proof (step04_sum_kernel_expansion P D X U Jphi) as Hphi.
  pose proof (step04_sum_kernel_expansion P D X U Jpsi) as Hpsi.
  assert (HS :
    sumN P (fun a => sumN P (fun b =>
      (1 + X a * X b + step04_delta (U a) (U b)) *
        (dot D (Jphi a) (Jphi b) + dot D (Jpsi a) (Jpsi b))))
    =
    sumN P (fun a => sumN P (fun b =>
      (1 + X a * X b + step04_delta (U a) (U b)) *
        dot D (Jphi a) (Jphi b)))
    + sumN P (fun a => sumN P (fun b =>
      (1 + X a * X b + step04_delta (U a) (U b)) *
        dot D (Jpsi a) (Jpsi b)))).
  { rewrite <- sumN_plus.
    apply sumN_ext; intros a Ha.
    rewrite <- sumN_plus.
    apply sumN_ext; intros b Hb.
    ring. }
  rewrite HS.
  rewrite Hphi, Hpsi.
  reflexivity.
Qed.
