From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0011_Kstar (x : Vec) (delta : nat -> nat -> R)
    (s s' : nat) : R :=
  1 + x s * x s' + delta s s'.

Definition v0011_SGA_compact
    (N : nat) (x : Vec) (delta : nat -> nat -> R)
    (Jphi Jphi' Jpsi : Vec) : R :=
  (- (1 / 2)) *
  ( sumN N (fun i => Jphi i * sumN N (fun j => v0011_Kstar x delta i j * Jphi j))
  + sumN N (fun i => Jphi' i * sumN N (fun j => v0011_Kstar x delta i j * Jphi' j))
  + sumN N (fun i => Jphi i * sumN N (fun j => v0011_Kstar x delta i j * Jphi' j))
  + sumN N (fun i => Jphi' i * sumN N (fun j => v0011_Kstar x delta i j * Jphi j))
  + sumN N (fun i => Jpsi i * sumN N (fun j => v0011_Kstar x delta i j * Jpsi j))).

Definition v0011_SGA_expanded
    (N : nat) (x : Vec) (delta : nat -> nat -> R)
    (Jphi Jphi' Jpsi : Vec) : R :=
  (- (1 / 2)) *
  ( sumN N (fun i => sumN N (fun j => v0011_Kstar x delta i j * (Jphi i * Jphi j)))
  + sumN N (fun i => sumN N (fun j => v0011_Kstar x delta i j * (Jphi' i * Jphi' j)))
  + sumN N (fun i => sumN N (fun j => v0011_Kstar x delta i j * (Jphi i * Jphi' j)))
  + sumN N (fun i => sumN N (fun j => v0011_Kstar x delta i j * (Jphi' i * Jphi j)))
  + sumN N (fun i => sumN N (fun j => v0011_Kstar x delta i j * (Jpsi i * Jpsi j)))).

Lemma v0011_sumN_mul :
  forall (n : nat) (f g : nat -> R),
    sumN n f * sumN n g =
    sumN n (fun i => sumN n (fun j => f i * g j)).
Proof.
  intros n f g.
  replace (sumN n f * sumN n g) with (sumN n g * sumN n f) by ring.
  rewrite <- (sumN_scale_l n (sumN n g) f).
  apply sumN_ext. intros i Hi.
  replace ((sumN n g) * f i) with (f i * sumN n g) by ring.
  rewrite <- (sumN_scale_l n (f i) g).
  reflexivity.
Qed.

Lemma v0011_expand_square_sum :
  forall (D K_dim : nat) (L : nat -> nat -> R) (q : Vec),
    sumN K_dim (fun k => (sumN D (fun i => L i k * q i)) ^ 2)
    =
    sumN K_dim (fun k =>
      sumN D (fun i =>
        sumN D (fun j => (L i k * q i) * (L j k * q j)))).
Proof.
  intros D K_dim L q.
  apply sumN_ext. intros k Hk.
  replace ((sumN D (fun i => L i k * q i)) ^ 2)
    with ((sumN D (fun i => L i k * q i)) *
          (sumN D (fun i => L i k * q i))) by ring.
  rewrite (v0011_sumN_mul D (fun i => L i k * q i) (fun i => L i k * q i)).
  reflexivity.
Qed.

Lemma v0011_inner_block :
  forall (K_dim : nat) (L : nat -> nat -> R) (q : Vec) (i j : nat),
    sumN K_dim (fun k => (L i k * q i) * (L j k * q j)) =
    q i * ((sumN K_dim (fun k => L i k * L j k)) * q j).
Proof.
  intros K_dim L q i j.
  replace (q i * ((sumN K_dim (fun k => L i k * L j k)) * q j))
    with ((q i * q j) * sumN K_dim (fun k => L i k * L j k)) by ring.
  rewrite <- (sumN_scale_l K_dim (q i * q j) (fun k => L i k * L j k)).
  apply sumN_ext. intros k Hk.
  ring.
Qed.

Lemma v0011_gaussian_quadratic_factor :
  forall (D K_dim : nat) (L : nat -> nat -> R) (q : Vec),
    sumN K_dim (fun k => (sumN D (fun i => L i k * q i)) ^ 2)
    =
    sumN D (fun i =>
      q i * sumN D (fun j =>
        (sumN K_dim (fun k => L i k * L j k)) * q j)).
Proof.
  intros D K_dim L q.
  rewrite v0011_expand_square_sum.
  rewrite (sumN_comm K_dim D
    (fun k i => sumN D (fun j => (L i k * q i) * (L j k * q j)))).
  apply sumN_ext. intros i Hi.
  rewrite (sumN_comm K_dim D
    (fun k j => (L i k * q i) * (L j k * q j))).
  rewrite <- (sumN_scale_l D (q i)
    (fun j => (sumN K_dim (fun k => L i k * L j k)) * q j)).
  apply sumN_ext. intros j Hj.
  exact (v0011_inner_block K_dim L q i j).
Qed.

Lemma v0011_gaussian_quadratic_identity :
  forall (D K_dim : nat) (L : nat -> nat -> R) (q : Vec),
    (- (1 / 2)) *
      sumN K_dim (fun k => (sumN D (fun i => L i k * q i)) ^ 2)
    =
    (- (1 / 2)) *
      sumN D (fun i =>
        q i * sumN D (fun j =>
          (sumN K_dim (fun k => L i k * L j k)) * q j)).
Proof.
  intros D K_dim L q.
  apply (f_equal (fun z : R => (- (1 / 2)) * z)).
  apply v0011_gaussian_quadratic_factor.
Qed.

Lemma v0011_bilinear_term :
  forall (N : nat) (K : nat -> nat -> R) (U V : Vec),
    sumN N (fun i => U i * sumN N (fun j => K i j * V j)) =
    sumN N (fun i => sumN N (fun j => K i j * (U i * V j))).
Proof.
  intros N K U V.
  apply sumN_ext. intros i Hi.
  rewrite <- (sumN_scale_l N (U i) (fun j => K i j * V j)).
  apply sumN_ext. intros j Hj.
  ring.
Qed.

Lemma v0011_SGA_expansion :
  forall (N : nat) (x : Vec) (delta : nat -> nat -> R)
         (Jphi Jphi' Jpsi : Vec),
    v0011_SGA_compact N x delta Jphi Jphi' Jpsi =
    v0011_SGA_expanded N x delta Jphi Jphi' Jpsi.
Proof.
  intros N x delta Jphi Jphi' Jpsi.
  unfold v0011_SGA_compact, v0011_SGA_expanded.
  repeat rewrite v0011_bilinear_term.
  reflexivity.
Qed.

Theorem v0011_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L : nat -> nat -> R) (q : Vec)
         (N : nat) (K : nat -> nat -> R) (U V : Vec)
         (x : Vec) (delta : nat -> nat -> R)
         (Jphi Jphi' Jpsi : Vec),
    ((- (1 / 2)) *
      sumN K_dim (fun k => (sumN D (fun i => L i k * q i)) ^ 2)
     =
     (- (1 / 2)) *
      sumN D (fun i =>
        q i * sumN D (fun j =>
          (sumN K_dim (fun k => L i k * L j k)) * q j)))
    /\
    ((- (1 / 2)) *
      sumN N (fun i => U i * sumN N (fun j => K i j * V j))
     =
     (- (1 / 2)) *
      sumN N (fun i => sumN N (fun j => K i j * (U i * V j))))
    /\
    (v0011_SGA_compact N x delta Jphi Jphi' Jpsi =
     v0011_SGA_expanded N x delta Jphi Jphi' Jpsi).
Proof.
  intros D K_dim L q N K U V x delta Jphi Jphi' Jpsi.
  repeat split.
  - exact (v0011_gaussian_quadratic_identity D K_dim L q).
  - apply (f_equal (fun z : R => (- (1 / 2)) * z)).
    exact (v0011_bilinear_term N K U V).
  - exact (v0011_SGA_expansion N x delta Jphi Jphi' Jpsi).
Qed.
