From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_bilinear_action (N : nat) (K : nat -> nat -> R) (J : nat -> Vec) : R :=
  - (1 / 2) * sumN 3%nat (fun a => sumN 3%nat (fun b => dot N (J a) (J b) * K a b)).

Definition step04_bilinear_expanded (N : nat) (K : nat -> nat -> R) (J : nat -> Vec) : R :=
  - (1 / 2) * (dot N (J 0%nat) (J 0%nat) * K 0%nat 0%nat +
                dot N (J 1%nat) (J 1%nat) * K 1%nat 1%nat +
                dot N (J 2%nat) (J 2%nat) * K 2%nat 2%nat) -
  (dot N (J 0%nat) (J 1%nat) * K 0%nat 1%nat +
   dot N (J 0%nat) (J 2%nat) * K 0%nat 2%nat +
   dot N (J 1%nat) (J 2%nat) * K 1%nat 2%nat).

Definition step04_gauss_quad (Kvar : R) (N : nat) (J : Vec) : R :=
  - (1 / 2) * Kvar * dot N J J.

Lemma step04_sumN3_double :
  forall f : nat -> nat -> R,
    sumN 3%nat (fun a => sumN 3%nat (fun b => f a b)) =
    f 0%nat 0%nat + f 0%nat 1%nat + f 0%nat 2%nat +
    f 1%nat 0%nat + f 1%nat 1%nat + f 1%nat 2%nat +
    f 2%nat 0%nat + f 2%nat 1%nat + f 2%nat 2%nat.
Proof.
  intros f.
  cbn [sumN].
  ring.
Qed.

Lemma step04_dot_add :
  forall (N : nat) (u v w z : Vec),
    dot N (fun i => u i + v i) (fun i => w i + z i) =
    dot N u w + dot N u z + dot N v w + dot N v z.
Proof.
  intros N u v w z.
  unfold dot.
  transitivity
    (sumN N (fun i => u i * w i + u i * z i + v i * w i + v i * z i)).
  - apply sumN_ext. intros i Hi. ring.
  - repeat rewrite sumN_plus. ring.
Qed.

Lemma step04_dot_square_add :
  forall (N : nat) (u v : Vec),
    dot N (fun i => u i + v i) (fun i => u i + v i) =
    dot N u u + 2 * dot N u v + dot N v v.
Proof.
  intros N u v.
  rewrite step04_dot_add.
  assert (Huv : dot N v u = dot N u v).
  { unfold dot. apply sumN_ext. intros i Hi. ring. }
  rewrite Huv.
  ring.
Qed.

Lemma step04_gauss_quad_add :
  forall (N : nat) (Kvar : R) (J1 J2 : Vec),
    step04_gauss_quad Kvar N (fun i => J1 i + J2 i) =
    step04_gauss_quad Kvar N J1 +
    step04_gauss_quad Kvar N J2 -
    (Kvar * dot N J1 J2).
Proof.
  intros N Kvar J1 J2.
  unfold step04_gauss_quad.
  rewrite step04_dot_square_add.
  field; repeat split; try lra; try nra.
Qed.

Lemma step04_gaussian_mgf_factor :
  forall (N : nat) (Kvar : R) (J1 J2 : Vec),
    exp (step04_gauss_quad Kvar N (fun i => J1 i + J2 i)) =
    exp (step04_gauss_quad Kvar N J1) *
    exp (step04_gauss_quad Kvar N J2) *
    exp (- (Kvar * dot N J1 J2)).
Proof.
  intros N Kvar J1 J2.
  rewrite step04_gauss_quad_add.
  replace (step04_gauss_quad Kvar N J1 + step04_gauss_quad Kvar N J2 - Kvar * dot N J1 J2)
    with (step04_gauss_quad Kvar N J1 + (step04_gauss_quad Kvar N J2 + (- (Kvar * dot N J1 J2)))) by ring.
  rewrite exp_plus.
  rewrite exp_plus.
  ring.
Qed.

Lemma step04_bilinear_expansion_aux :
  forall (N : nat) (K : nat -> nat -> R) (J : nat -> Vec),
    (forall a b : nat, K a b = K b a) ->
    step04_bilinear_action N K J = step04_bilinear_expanded N K J.
Proof.
  intros N K J HK.
  assert (Hdot : forall u v : Vec, dot N u v = dot N v u).
  { intros u v. unfold dot. apply sumN_ext. intros i Hi. ring. }
  unfold step04_bilinear_action, step04_bilinear_expanded.
  rewrite step04_sumN3_double.
  cbn beta.
  rewrite (Hdot (J 1%nat) (J 0%nat)).
  rewrite (Hdot (J 2%nat) (J 0%nat)).
  rewrite (Hdot (J 2%nat) (J 1%nat)).
  rewrite (HK 1%nat 0%nat).
  rewrite (HK 2%nat 0%nat).
  rewrite (HK 2%nat 1%nat).
  field; repeat split; try lra; try nra.
Qed.

Theorem v0110_step04_gaussian_bilinear_expansion :
  forall (N : nat) (Kvar : R) (J1 J2 : Vec)
         (K : nat -> nat -> R) (Jcur : nat -> Vec),
    (forall a b : nat, K a b = K b a) ->
    (step04_bilinear_action N K Jcur = step04_bilinear_expanded N K Jcur) /\
    (step04_gauss_quad Kvar N (fun i => J1 i + J2 i) =
     step04_gauss_quad Kvar N J1 +
     step04_gauss_quad Kvar N J2 -
     (Kvar * dot N J1 J2)) /\
    (exp (step04_gauss_quad Kvar N (fun i => J1 i + J2 i)) =
     exp (step04_gauss_quad Kvar N J1) *
     exp (step04_gauss_quad Kvar N J2) *
     exp (- (Kvar * dot N J1 J2))).
Proof.
  intros N Kvar J1 J2 K Jcur HK.
  repeat match goal with |- _ /\ _ => split end.
  - exact (step04_bilinear_expansion_aux N K Jcur HK).
  - exact (step04_gauss_quad_add N Kvar J1 J2).
  - exact (step04_gaussian_mgf_factor N Kvar J1 J2).
Qed.
