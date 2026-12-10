From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0014_H (B : nat) (h : nat -> nat -> R) (n : nat) : R :=
  (1 / INR B) * sumN B (fun b => h n b * h n b).

Definition v0014_U (B : nat) (z h : nat -> nat -> R) (n : nat) : R :=
  (1 / INR B) * sumN B (fun b => z n b * h n b).

Definition v0014_Q (B : nat) (z : nat -> nat -> R) (n : nat) : R :=
  (1 / INR B) * sumN B (fun b => z n b * z n b).

Definition v0014_S_pair (N : nat) (LH LU LQ H U Q : nat -> R) : R :=
  sumN N (fun n => LH n * H n + 2 * LU n * U n + LQ n * Q n).

Definition v0014_S_AC (N : nat) (Xh X H U Q : nat -> R) : R :=
  (- (1 / 2)) * sumN N (fun n =>
    Xh n * Xh n * H n + 2 * Xh n * U n * X n + X n * X n * Q n).

Definition v0014_S_traj (N B : nat) (LH LU LQ : nat -> R) (Sk : nat -> R)
  (h z : nat -> nat -> R) : R :=
  sumN B Sk -
  (1 / INR B) * sumN N (fun n =>
    LH n * sumN B (fun b => h n b * h n b) +
    2 * LU n * sumN B (fun b => z n b * h n b) +
    LQ n * sumN B (fun b => z n b * z n b)).

Definition v0014_Qmicro (N : nat) (Xh X : nat -> R)
  (h z : nat -> nat -> R) (b : nat) : R :=
  sumN N (fun n =>
    (Xh n * h n b + X n * z n b) *
    (Xh n * h n b + X n * z n b)).

Definition v0014_AAC (B : nat) (Xh X : nat -> R)
  (h z : nat -> nat -> R) (n : nat) : R :=
  Xh n * Xh n * v0014_H B h n +
  2 * Xh n * v0014_U B z h n * X n +
  X n * X n * v0014_Q B z n.

Definition v0014_S_GA (N B : nat) (Xh X : nat -> R) (Sk : nat -> R)
  (h z : nat -> nat -> R) : R :=
  sumN B (fun b =>
    Sk b - (1 / 2) * (1 / INR B) * v0014_Qmicro N Xh X h z b).

Lemma v0014_micro_batch_expand :
  forall (B : nat) (xh x : R) (h z : nat -> R),
    sumN B (fun b => (xh * h b + x * z b) * (xh * h b + x * z b))
    = xh * xh * sumN B (fun b => h b * h b) +
      2 * xh * x * sumN B (fun b => z b * h b) +
      x * x * sumN B (fun b => z b * z b).
Proof.
  intros B xh x h z.
  replace (sumN B (fun b => (xh * h b + x * z b) * (xh * h b + x * z b)))
    with (sumN B (fun b =>
      (xh * xh) * (h b * h b) +
      (2 * xh * x) * (z b * h b) +
      (x * x) * (z b * z b)))
    by (apply sumN_ext; intros b Hb; ring).
  rewrite sumN_plus.
  rewrite sumN_plus.
  rewrite sumN_scale_l.
  rewrite sumN_scale_l.
  rewrite sumN_scale_l.
  ring.
Qed.

Theorem v0014_step06_macro_action_three_part_split :
  forall (N B : nat) (LH LU LQ Xh X : nat -> R)
         (Sk : nat -> R) (h z : nat -> nat -> R),
    (0 < B)%nat ->
    v0014_S_pair N LH LU LQ (v0014_H B h) (v0014_U B z h) (v0014_Q B z)
    + v0014_S_AC N Xh X (v0014_H B h) (v0014_U B z h) (v0014_Q B z)
    + v0014_S_traj N B LH LU LQ Sk h z
    = v0014_S_GA N B Xh X Sk h z.
Proof.
  intros N B LH LU LQ Xh X Sk h z Hpos.
  assert (Hpair :
    v0014_S_pair N LH LU LQ (v0014_H B h) (v0014_U B z h) (v0014_Q B z)
    = (1 / INR B) *
      sumN N (fun n =>
        LH n * sumN B (fun b => h n b * h n b) +
        2 * LU n * sumN B (fun b => z n b * h n b) +
        LQ n * sumN B (fun b => z n b * z n b))).
  {
    unfold v0014_S_pair, v0014_H, v0014_U, v0014_Q.
    rewrite <- (sumN_scale_l N (1 / INR B)
      (fun n =>
        LH n * sumN B (fun b => h n b * h n b) +
        2 * LU n * sumN B (fun b => z n b * h n b) +
        LQ n * sumN B (fun b => z n b * z n b))).
    apply sumN_ext.
    intros n Hn.
    ring.
  }
  assert (HGA :
    v0014_S_GA N B Xh X Sk h z =
    sumN B Sk -
    (1 / 2) * sumN N (fun n => v0014_AAC B Xh X h z n)).
  {
    unfold v0014_S_GA, v0014_Qmicro.
    rewrite sumN_minus.
    rewrite sumN_scale_l.
    rewrite (sumN_comm B N (fun b n =>
      (Xh n * h n b + X n * z n b) *
      (Xh n * h n b + X n * z n b))).
    assert (Hcoef :
      ((1 / 2) * (1 / INR B)) *
        sumN N (fun n =>
          sumN B (fun b =>
            (Xh n * h n b + X n * z n b) *
            (Xh n * h n b + X n * z n b)))
      = (1 / 2) * sumN N (fun n => v0014_AAC B Xh X h z n)).
    {
      rewrite <- (sumN_scale_l N ((1 / 2) * (1 / INR B))
        (fun n =>
          sumN B (fun b =>
            (Xh n * h n b + X n * z n b) *
            (Xh n * h n b + X n * z n b)))).
      rewrite <- (sumN_scale_l N (1 / 2)
        (fun n => v0014_AAC B Xh X h z n)).
      apply sumN_ext.
      intros n Hn.
      rewrite v0014_micro_batch_expand.
      unfold v0014_AAC, v0014_H, v0014_U, v0014_Q.
      ring.
    }
    rewrite Hcoef.
    reflexivity.
  }
  unfold v0014_S_AC, v0014_S_traj.
  rewrite Hpair.
  rewrite HGA.
  unfold v0014_AAC.
  ring.
Qed.
