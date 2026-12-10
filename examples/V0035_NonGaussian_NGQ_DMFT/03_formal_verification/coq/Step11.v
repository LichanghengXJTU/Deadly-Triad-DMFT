From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
Open Scope R_scope.

Definition ngq11_S (rate I1 I2 I3 : R) : R :=
  exp (- rate * I1) + exp (- rate * I2) + exp (- rate * I3).

Definition ngq11_w1 (rate I1 I2 I3 : R) : R :=
  exp (- rate * I1) / ngq11_S rate I1 I2 I3.

Definition ngq11_w2 (rate I1 I2 I3 : R) : R :=
  exp (- rate * I2) / ngq11_S rate I1 I2 I3.

Definition ngq11_w3 (rate I1 I2 I3 : R) : R :=
  exp (- rate * I3) / ngq11_S rate I1 I2 I3.

Definition ngq11_Tmax (rate I2 : R) : R := ln rate / I2.

Definition ngq11_znext (z w1 w2 w3 d1 d2 d3 : R) : R :=
  z + (w1 * d1 + w2 * d2 + w3 * d3).

Definition ngq11_theta_next (theta : R) : R :=
  theta + sumN 3 (fun _ : nat => 0).

Definition ngq11_Mupdate
    (Sigma_zz Cng Mn : nat -> nat -> R) : nat -> nat -> R :=
  fun i j => Sigma_zz i j + Cng i j + Cng j i + Mn i j.

Definition ngq11_mmul
    (p q r : nat) (A B : nat -> nat -> R) : nat -> nat -> R :=
  fun i j => sumN q (fun k => A i k * B k j).

Definition ngq11_mtrans
    (p q : nat) (A : nat -> nat -> R) : nat -> nat -> R :=
  fun i j => A j i.

Definition ngq11_mtrace
    (n : nat) (A : nat -> nat -> R) : R :=
  sumN n (fun i => A i i).

Definition ngq11_mfrob
    (p q : nat) (A B : nat -> nat -> R) : R :=
  sumN p (fun i => sumN q (fun j => A i j * B i j)).

Lemma ngq11_sumN_scale_r :
  forall (n : nat) (f : nat -> R) (c : R),
    sumN n (fun i => f i * c) = sumN n f * c.
Proof.
  intros n f c.
  transitivity (sumN n (fun i => c * f i)).
  - apply sumN_ext. intros i Hi. ring.
  - rewrite (sumN_scale_l n c f). ring.
Qed.

Lemma ngq11_sumN_mul_mn :
  forall (m n : nat) (f g : nat -> R),
    sumN m f * sumN n g =
    sumN m (fun i => sumN n (fun j => f i * g j)).
Proof.
  intros m n f g.
  transitivity (sumN m (fun i => f i * sumN n g)).
  - rewrite <- (ngq11_sumN_scale_r m f (sumN n g)). reflexivity.
  - apply sumN_ext. intros i Hi.
    rewrite (sumN_scale_l n (f i) g). reflexivity.
Qed.

Lemma ngq11_mfrob_mmul_expand :
  forall (p q : nat) (Kphi M1mat Kpsi M2mat : nat -> nat -> R),
    ngq11_mfrob p q
      (ngq11_mmul p p q Kphi M1mat)
      (ngq11_mmul p q q M2mat (ngq11_mtrans q q Kpsi)) =
    sumN p (fun i => sumN q (fun j => sumN p (fun k => sumN q (fun l =>
      Kphi i k * M1mat k j * M2mat i l * Kpsi j l)))).
Proof.
  intros p q Kphi M1mat Kpsi M2mat.
  unfold ngq11_mfrob, ngq11_mmul, ngq11_mtrans.
  apply sumN_ext. intros i Hi.
  apply sumN_ext. intros j Hj.
  rewrite (ngq11_sumN_mul_mn p q
    (fun k => Kphi i k * M1mat k j)
    (fun l => M2mat i l * Kpsi j l)).
  apply sumN_ext. intros k Hk.
  apply sumN_ext. intros l Hl.
  ring.
Qed.

Lemma ngq11_trace_mmul_expand :
  forall (p q : nat) (Kphi M1mat Kpsi M2mat : nat -> nat -> R),
    ngq11_mtrace p
      (ngq11_mmul p q p
        (ngq11_mmul p q q (ngq11_mmul p p q Kphi M1mat) Kpsi)
        (ngq11_mtrans p q M2mat)) =
    sumN p (fun i => sumN q (fun c => sumN q (fun j => sumN p (fun k =>
      Kphi i k * M1mat k j * Kpsi j c * M2mat i c)))).
Proof.
  intros p q Kphi M1mat Kpsi M2mat.
  unfold ngq11_mtrace, ngq11_mmul, ngq11_mtrans.
  apply sumN_ext. intros i Hi.
  apply sumN_ext. intros c Hc.
  rewrite <- (ngq11_sumN_scale_r q
    (fun j => (sumN p (fun k => Kphi i k * M1mat k j)) * Kpsi j c)
    (M2mat i c)).
  apply sumN_ext. intros j Hj.
  transitivity ((sumN p (fun k => Kphi i k * M1mat k j)) *
                (Kpsi j c * M2mat i c)).
  - ring.
  - rewrite <- (ngq11_sumN_scale_r p
       (fun k => Kphi i k * M1mat k j)
       (Kpsi j c * M2mat i c)).
    apply sumN_ext. intros k Hk.
    ring.
Qed.

Lemma ngq11_gram_isometry_general :
  forall (p q : nat) (Kphi M1mat Kpsi M2mat : nat -> nat -> R),
    ngq11_mfrob p q
      (ngq11_mmul p p q Kphi M1mat)
      (ngq11_mmul p q q M2mat (ngq11_mtrans q q Kpsi)) =
    ngq11_mtrace p
      (ngq11_mmul p q p
        (ngq11_mmul p q q (ngq11_mmul p p q Kphi M1mat) Kpsi)
        (ngq11_mtrans p q M2mat)).
Proof.
  intros p q Kphi M1mat Kpsi M2mat.
  rewrite ngq11_mfrob_mmul_expand.
  rewrite ngq11_trace_mmul_expand.
  apply sumN_ext. intros i Hi.
  transitivity (sumN q (fun j => sumN q (fun l => sumN p (fun k =>
    Kphi i k * M1mat k j * M2mat i l * Kpsi j l)))).
  - apply sumN_ext. intros j Hj.
    rewrite (sumN_comm p q (fun k l =>
      Kphi i k * M1mat k j * M2mat i l * Kpsi j l)).
    reflexivity.
  - transitivity (sumN q (fun l => sumN q (fun j => sumN p (fun k =>
      Kphi i k * M1mat k j * M2mat i l * Kpsi j l)))).
    + rewrite (sumN_comm q q (fun j l => sumN p (fun k =>
        Kphi i k * M1mat k j * M2mat i l * Kpsi j l))).
      reflexivity.
    + apply sumN_ext. intros l Hl.
      apply sumN_ext. intros j Hj.
      apply sumN_ext. intros k Hk.
      ring.
Qed.

Lemma ngq11_cramer_weights_sum :
  forall rate I1 I2 I3 : R,
    ngq11_w1 rate I1 I2 I3 +
    ngq11_w2 rate I1 I2 I3 +
    ngq11_w3 rate I1 I2 I3 = 1.
Proof.
  intros rate I1 I2 I3.
  unfold ngq11_w1, ngq11_w2, ngq11_w3, ngq11_S.
  assert (H1 : 0 < exp (- rate * I1)) by apply exp_pos.
  assert (H2 : 0 < exp (- rate * I2)) by apply exp_pos.
  assert (H3 : 0 < exp (- rate * I3)) by apply exp_pos.
  assert (Hneq : exp (- rate * I1) + exp (- rate * I2) + exp (- rate * I3) <> 0).
  { apply Rgt_not_eq. lra. }
  field; exact Hneq.
Qed.

Lemma ngq11_tmax_identity :
  forall rate I2 : R,
    I2 <> 0 -> ngq11_Tmax rate I2 * I2 = ln rate.
Proof.
  intros rate I2 H.
  unfold ngq11_Tmax.
  field; exact H.
Qed.

Lemma ngq11_theta_identity :
  forall theta : R, ngq11_theta_next theta = theta.
Proof.
  intros theta.
  unfold ngq11_theta_next.
  rewrite sumN_zero.
  ring.
Qed.

Lemma ngq11_z_update_identity :
  forall z w1 w2 w3 d1 d2 d3 : R,
    ngq11_znext z w1 w2 w3 d1 d2 d3 - z =
    w1 * d1 + w2 * d2 + w3 * d3.
Proof.
  intros z w1 w2 w3 d1 d2 d3.
  unfold ngq11_znext.
  ring.
Qed.

Lemma ngq11_M_update_identity :
  forall (Sigma_zz Cng Mn : nat -> nat -> R) (i j : nat),
    ngq11_Mupdate Sigma_zz Cng Mn i j - Mn i j =
    Sigma_zz i j + Cng i j + Cng j i.
Proof.
  intros Sigma_zz Cng Mn i j.
  unfold ngq11_Mupdate.
  ring.
Qed.

Theorem v0035_ngq_step11_cramer_quenched_and_gram_isometry :
  forall (rate I1 I2 I3 : R)
         (zbar d1 d2 d3 theta_mu : R)
         (Sigma_zz Cng Mn : nat -> nat -> R)
         (p q : nat)
         (Kphi M1mat Kpsi M2mat : nat -> nat -> R),
    0 < I2 ->
    (ngq11_w1 rate I1 I2 I3 +
     ngq11_w2 rate I1 I2 I3 +
     ngq11_w3 rate I1 I2 I3 = 1) /\
    (ngq11_Tmax rate I2 * I2 = ln rate) /\
    (ngq11_znext zbar
       (ngq11_w1 rate I1 I2 I3)
       (ngq11_w2 rate I1 I2 I3)
       (ngq11_w3 rate I1 I2 I3) d1 d2 d3 - zbar =
     ngq11_w1 rate I1 I2 I3 * d1 +
     ngq11_w2 rate I1 I2 I3 * d2 +
     ngq11_w3 rate I1 I2 I3 * d3) /\
    (ngq11_theta_next theta_mu = theta_mu) /\
    (forall i j : nat,
       ngq11_Mupdate Sigma_zz Cng Mn i j - Mn i j =
       Sigma_zz i j + Cng i j + Cng j i) /\
    (ngq11_mfrob p q
       (ngq11_mmul p p q Kphi M1mat)
       (ngq11_mmul p q q M2mat (ngq11_mtrans q q Kpsi)) =
     ngq11_mtrace p
       (ngq11_mmul p q p
         (ngq11_mmul p q q (ngq11_mmul p p q Kphi M1mat) Kpsi)
         (ngq11_mtrans p q M2mat))).
Proof.
  intros rate I1 I2 I3 zbar d1 d2 d3 theta_mu Sigma_zz Cng Mn p q Kphi M1mat Kpsi M2mat HI2.
  repeat split.
  - apply ngq11_cramer_weights_sum.
  - apply ngq11_tmax_identity. apply Rgt_not_eq. exact HI2.
  - apply ngq11_z_update_identity.
  - apply ngq11_theta_identity.
  - intros i j. apply ngq11_M_update_identity.
  - apply ngq11_gram_isometry_general.
Qed.
