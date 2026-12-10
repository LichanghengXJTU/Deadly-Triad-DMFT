From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Lemma v0020_step06_INR_nonneg_local :
  forall n : nat, 0 <= INR n.
Proof.
  induction n as [| n IH].
  - simpl. lra.
  - rewrite S_INR. lra.
Qed.

Lemma v0020_step06_INR_pos_local :
  forall n : nat, (0 < n)%nat -> 0 < INR n.
Proof.
  intros n Hn.
  destruct n as [| n'].
  - inversion Hn.
  - rewrite S_INR.
    assert (Hnonneg : 0 <= INR n') by (apply v0020_step06_INR_nonneg_local).
    lra.
Qed.

Lemma v0020_step06_sumN_const_local :
  forall (n : nat) (c : R),
    sumN n (fun _ : nat => c) = c * INR n.
Proof.
  induction n as [| n IH]; intros c.
  - cbn [sumN]. simpl. ring.
  - cbn [sumN]. rewrite IH. rewrite (S_INR n). ring.
Qed.

Lemma v0020_step06_sumN_square_diff_local :
  forall (N : nat) (O : nat -> R) (Obar : R),
    sumN N (fun b : nat => (1 / 2) * (O b - Obar) ^ 2)
    = (1 / 2) * sumN N (fun b : nat => (O b) ^ 2)
      - Obar * sumN N O
      + (INR N / 2) * Obar ^ 2.
Proof.
  intros N O Obar.
  assert (Hpt : forall b : nat,
      (1 / 2) * (O b - Obar) ^ 2
      = (1 / 2) * (O b) ^ 2 - Obar * (O b) + (1 / 2) * Obar ^ 2).
  { intros b. field; lra. }
  rewrite (sumN_ext N
    (fun b : nat => (1 / 2) * (O b - Obar) ^ 2)
    (fun b : nat => (1 / 2) * (O b) ^ 2 - Obar * (O b) + (1 / 2) * Obar ^ 2)
    (fun i (_ : (i < N)%nat) => Hpt i)).
  rewrite (sumN_plus N
    (fun b : nat => (1 / 2) * (O b) ^ 2 - Obar * (O b))
    (fun _ : nat => (1 / 2) * Obar ^ 2)).
  rewrite (sumN_minus N
    (fun b : nat => (1 / 2) * (O b) ^ 2)
    (fun b : nat => Obar * (O b))).
  rewrite (sumN_scale_l N (1 / 2) (fun b : nat => (O b) ^ 2)).
  rewrite (sumN_scale_l N Obar O).
  rewrite (v0020_step06_sumN_const_local N ((1 / 2) * Obar ^ 2)).
  field; lra.
Qed.

Theorem v0020_ngq_step06_weighted_macro_split :
  forall (N : nat) (O Lambda logP : nat -> R) (Obar : R),
    (N > 0)%nat ->
    Obar = (1 / INR N) * sumN N O ->
    (INR N / 2) * Obar ^ 2 +
      (sumN N (fun b : nat => Lambda b * (Obar - O b)) +
       sumN N (fun b : nat =>
         (1 / 2) * (O b - Obar) ^ 2 +
         Lambda b * (O b - Obar) - logP b))
    = sumN N (fun b : nat => (1 / 2) * (O b) ^ 2 - logP b).
Proof.
  intros N O Lambda logP Obar HN HObar.
  assert (HINR : INR N <> 0).
  { apply Rgt_not_eq.
    apply v0020_step06_INR_pos_local.
    exact HN. }
  assert (Hac_traj :
      sumN N (fun b : nat => Lambda b * (Obar - O b)) +
      sumN N (fun b : nat =>
        (1 / 2) * (O b - Obar) ^ 2 +
        Lambda b * (O b - Obar) - logP b)
      = sumN N (fun b : nat =>
        (1 / 2) * (O b - Obar) ^ 2 - logP b)).
  {
    rewrite <- (sumN_plus N
      (fun b : nat => Lambda b * (Obar - O b))
      (fun b : nat =>
        (1 / 2) * (O b - Obar) ^ 2 +
        Lambda b * (O b - Obar) - logP b)).
    apply sumN_ext.
    intros b Hb.
    field; lra.
  }
  rewrite Hac_traj.
  assert (Hdev :
      sumN N (fun b : nat => (1 / 2) * (O b - Obar) ^ 2 - logP b)
      = sumN N (fun b : nat => (1 / 2) * (O b - Obar) ^ 2) - sumN N logP).
  {
    rewrite (sumN_minus N
      (fun b : nat => (1 / 2) * (O b - Obar) ^ 2)
      logP).
    reflexivity.
  }
  rewrite Hdev.
  assert (Hsq := v0020_step06_sumN_square_diff_local N O Obar).
  rewrite Hsq.
  assert (Hsum : sumN N O = Obar * INR N).
  {
    rewrite HObar.
    field.
    exact HINR.
  }
  rewrite Hsum.
  assert (HGA :
      sumN N (fun b : nat => (1 / 2) * (O b) ^ 2 - logP b)
      = (1 / 2) * sumN N (fun b : nat => (O b) ^ 2) - sumN N logP).
  {
    rewrite (sumN_minus N
      (fun b : nat => (1 / 2) * (O b) ^ 2)
      logP).
    rewrite (sumN_scale_l N (1 / 2) (fun b : nat => (O b) ^ 2)).
    reflexivity.
  }
  rewrite HGA.
  field; lra.
Qed.
