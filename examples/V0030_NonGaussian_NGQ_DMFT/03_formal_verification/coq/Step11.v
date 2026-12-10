From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0030_cram_den (Rr : nat) (v : nat -> R) : R :=
  sumN Rr (fun r : nat => exp (- (INR Rr * v r))).

Definition v0030_cram_weight (Rr : nat) (v : nat -> R) (q : nat) : R :=
  exp (- (INR Rr * v q)) / v0030_cram_den Rr v.

Definition v0030_tmax (Rr : nat) (I2 : R) : R :=
  ln (INR Rr) / I2.

Definition v0030_sum2 (f : nat -> R) : R :=
  f 0%nat + f 1%nat.

Definition v0030_sum3 (f : nat -> R) : R :=
  f 0%nat + f 1%nat + f 2%nat.

Definition v0030_gram_lhs
    (K1 M1 K2 M2 : nat -> nat -> R) : R :=
  v0030_sum2 (fun i : nat =>
    v0030_sum3 (fun j : nat =>
      (v0030_sum2 (fun k : nat => K1 i k * M1 k j)) *
      (v0030_sum3 (fun l : nat => M2 i l * K2 j l)))).

Definition v0030_gram_rhs
    (K1 M1 K2 M2 : nat -> nat -> R) : R :=
  v0030_sum2 (fun i : nat =>
    v0030_sum3 (fun l : nat =>
      (v0030_sum3 (fun j : nat =>
         (v0030_sum2 (fun k : nat => K1 i k * M1 k j)) * K2 j l)) *
      M2 i l)).

Theorem v0030_ngq_step11_cramer_quenched_and_gram_isometry :
  forall (Rr : nat) (v : nat -> R)
         (K1 M1 K2 M2 : nat -> nat -> R) (I2 : R),
    0 < v0030_cram_den Rr v ->
    I2 <> 0 ->
    and
      (sumN Rr (fun q : nat => v0030_cram_weight Rr v q) = 1)
      (and
         (I2 * v0030_tmax Rr I2 = ln (INR Rr))
         (v0030_gram_lhs K1 M1 K2 M2 = v0030_gram_rhs K1 M1 K2 M2)).
Proof.
  intros Rr v K1 M1 K2 M2 I2 Hden HI2.
  repeat split.
  - unfold v0030_cram_weight, v0030_cram_den in *.
    set (Z := sumN Rr (fun r : nat => exp (- (INR Rr * v r)))) in *.
    assert (HZne : Z <> 0) by lra.
    transitivity
      (sumN Rr (fun r : nat => (1 / Z) * exp (- (INR Rr * v r)))).
    + apply sumN_ext.
      intros q Hq.
      field. lra.
    + rewrite sumN_scale_l.
      unfold Z in *.
      field. lra.
  - unfold v0030_tmax.
    field. exact HI2.
  - unfold v0030_gram_lhs, v0030_gram_rhs, v0030_sum2, v0030_sum3.
    simpl.
    ring.
Qed.
