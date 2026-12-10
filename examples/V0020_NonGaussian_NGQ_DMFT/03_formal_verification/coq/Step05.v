From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition batch_avg (B : nat) (X : nat -> R) : R :=
  sumN B X / INR B.

Definition h_loc (N : nat) (w : Vec) (phi : nat -> Vec) (b : nat) : R :=
  dot N w (phi b) / sqrt (INR N).

Definition u_loc (M : nat) (theta : Vec) (psi : nat -> Vec) (b : nat) : R :=
  dot M theta (psi b) / sqrt (INR M).

Definition Qww_def (B : nat) (kc : R) (h : nat -> R) : R :=
  kc ^ 2 * batch_avg B (fun b => (h b) ^ 2).

Definition Qpipi_def (B : nat) (ka : R) (F : nat -> R) (u : nat -> R) : R :=
  ka ^ 2 * batch_avg B (fun b => (F b) ^ 2 * (u b) ^ 2).

Definition Qwpi_def (B : nat) (kc ka : R) (F h u : nat -> R) : R :=
  kc * ka * batch_avg B (fun b => F b * h b * u b).

Definition Qww_trace (B : nat) (H : nat -> R) : R :=
  batch_avg B (fun b => (H b) ^ 2).

Definition Qpipi_trace (B : nat) (U : nat -> R) : R :=
  batch_avg B (fun b => (U b) ^ 2).

Definition Qwpi_trace (B : nat) (H U : nat -> R) : R :=
  batch_avg B (fun b => H b * U b).

Lemma batch_avg_square_scale :
  forall (B : nat) (c : R) (X : nat -> R),
    batch_avg B (fun b => (c * X b) ^ 2) =
    c ^ 2 * batch_avg B (fun b => (X b) ^ 2).
Proof.
  intros B c X.
  unfold batch_avg.
  assert (Hsum : sumN B (fun b => (c * X b) ^ 2) =
                 sumN B (fun b => c ^ 2 * (X b) ^ 2)).
  { apply sumN_ext.
    intros i Hi.
    ring. }
  rewrite Hsum.
  rewrite sumN_scale_l.
  unfold Rdiv.
  ring.
Qed.

Lemma batch_avg_square_mul_scale :
  forall (B : nat) (c : R) (X Y : nat -> R),
    batch_avg B (fun b => (c * (X b * Y b)) ^ 2) =
    c ^ 2 * batch_avg B (fun b => (X b) ^ 2 * (Y b) ^ 2).
Proof.
  intros B c X Y.
  unfold batch_avg.
  assert (Hsum : sumN B (fun b => (c * (X b * Y b)) ^ 2) =
                 sumN B (fun b => c ^ 2 * ((X b) ^ 2 * (Y b) ^ 2))).
  { apply sumN_ext.
    intros i Hi.
    ring. }
  rewrite Hsum.
  rewrite sumN_scale_l.
  unfold Rdiv.
  ring.
Qed.

Lemma batch_avg_Qwpi_scale :
  forall (B : nat) (kc ka : R) (F h u : nat -> R),
    batch_avg B (fun b => (kc * h b) * (ka * (F b * u b))) =
    kc * ka * batch_avg B (fun b => F b * h b * u b).
Proof.
  intros B kc ka F h u.
  unfold batch_avg.
  assert (Hsum :
    sumN B (fun b => (kc * h b) * (ka * (F b * u b))) =
    sumN B (fun b => (kc * ka) * (F b * h b * u b))).
  { apply sumN_ext.
    intros i Hi.
    ring. }
  rewrite Hsum.
  rewrite sumN_scale_l.
  unfold Rdiv.
  ring.
Qed.

Theorem v0020_ngq_step05_trace_Q_parameters :
  forall (B N M : nat) (w theta_pi : Vec)
         (phi psi : nat -> Vec) (F : nat -> R) (kc ka : R),
    (0 < B)%nat ->
    (0 < N)%nat ->
    (0 < M)%nat ->
    Qww_trace B (fun b => kc * h_loc N w phi b) =
      Qww_def B kc (h_loc N w phi) /\
    Qpipi_trace B (fun b => ka * (F b * u_loc M theta_pi psi b)) =
      Qpipi_def B ka F (u_loc M theta_pi psi) /\
    Qwpi_trace B (fun b => kc * h_loc N w phi b)
                (fun b => ka * (F b * u_loc M theta_pi psi b)) =
      Qwpi_def B kc ka F (h_loc N w phi) (u_loc M theta_pi psi).
Proof.
  intros B N M w theta_pi phi psi F kc ka HB HN HM.
  unfold Qww_trace, Qpipi_trace, Qwpi_trace,
         Qww_def, Qpipi_def, Qwpi_def.
  repeat split.
  - apply batch_avg_square_scale.
  - apply batch_avg_square_mul_scale.
  - apply batch_avg_Qwpi_scale.
Qed.
