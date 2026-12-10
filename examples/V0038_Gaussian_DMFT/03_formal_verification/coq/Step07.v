From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition S_collective_pair (B LH LQ U H Q LU : R) : R :=
  - (B / 2) * LH * H - B * LU * U - (B / 2) * LQ * Q.

Definition S_t_derivative_at_zero
  (B dLH dLU dLQ H U Q h r Fsq : R) : R :=
  - (B / 2) * dLH * H - B * dLU * U - (B / 2) * dLQ * Q
  + (B / 2) * dLH * h + B * dLU * r + (B / 2) * dLQ * Fsq
  + (B * dLH * (H - h) + 2 * B * dLU * (U - r) + B * dLQ * (Q - Fsq)).

Definition self_consistency_variation
  (B dLH dLU dLQ H U Q h r Fsq : R) : R :=
  (B / 2) * dLH * (H - h) + B * dLU * (U - r)
  + (B / 2) * dLQ * (Q - Fsq).

Definition kernel_lhs (p11 p12 p21 p22 cw1 cw2 s : R) : R :=
  (1 / s) *
    (p11 * ((1 / s) * (p11 * cw1 + p21 * cw2)) +
     p12 * ((1 / s) * (p12 * cw1 + p22 * cw2))).

Definition kernel_rhs (p11 p12 p21 p22 cw1 cw2 N : R) : R :=
  (1 / N) *
    (((p11 * p11 + p12 * p12) * cw1) +
     ((p11 * p21 + p12 * p22) * cw2)).

Lemma step07_pair_zero :
  forall B LH LQ U H Q LU : R,
    LH = 0 -> LQ = 0 -> U = 0 ->
    S_collective_pair B LH LQ U H Q LU = 0.
Proof.
  intros B LH LQ U H Q LU HL HQ HU.
  unfold S_collective_pair.
  rewrite HL, HQ, HU.
  ring.
Qed.

Lemma step07_gateaux_variation :
  forall B dLH dLU dLQ H U Q h r Fsq : R,
    S_t_derivative_at_zero B dLH dLU dLQ H U Q h r Fsq =
    self_consistency_variation B dLH dLU dLQ H U Q h r Fsq.
Proof.
  intros.
  unfold S_t_derivative_at_zero, self_consistency_variation.
  field; lra.
Qed.

Lemma step07_variation_zero :
  forall B dLH dLU dLQ H U Q h r Fsq : R,
    H = h -> U = r -> Q = Fsq ->
    self_consistency_variation B dLH dLU dLQ H U Q h r Fsq = 0.
Proof.
  intros B dLH dLU dLQ H U Q h r Fsq HH HU HQ.
  unfold self_consistency_variation.
  rewrite HH, HU, HQ.
  ring.
Qed.

Lemma step07_kernel_span :
  forall p11 p12 p21 p22 cw1 cw2 N s : R,
    N <> 0 -> s <> 0 -> s * s = N ->
    kernel_lhs p11 p12 p21 p22 cw1 cw2 s =
    kernel_rhs p11 p12 p21 p22 cw1 cw2 N.
Proof.
  intros p11 p12 p21 p22 cw1 cw2 N s _HN Hs0 Hsq.
  assert (Hs2 : s * s <> 0).
  { intro H.
    apply Hs0.
    destruct (Rmult_integral s s H) as [H0 | H0]; exact H0. }
  unfold kernel_lhs, kernel_rhs.
  rewrite <- Hsq.
  field; try assumption; lra.
Qed.

Theorem v0038_step07_causal_saddle_reduction :
  forall (B LH LQ LU U H Q dLH dLU dLQ h r Fsq
          p11 p12 p21 p22 cw1 cw2 N s : R),
    (LH = 0 -> LQ = 0 -> U = 0 ->
       S_collective_pair B LH LQ U H Q LU = 0)
    /\ (S_t_derivative_at_zero B dLH dLU dLQ H U Q h r Fsq =
        self_consistency_variation B dLH dLU dLQ H U Q h r Fsq)
    /\ (H = h -> U = r -> Q = Fsq ->
        self_consistency_variation B dLH dLU dLQ H U Q h r Fsq = 0)
    /\ (N <> 0 -> s <> 0 -> s * s = N ->
        kernel_lhs p11 p12 p21 p22 cw1 cw2 s =
        kernel_rhs p11 p12 p21 p22 cw1 cw2 N).
Proof.
  intros B LH LQ LU U H Q dLH dLU dLQ h r Fsq
         p11 p12 p21 p22 cw1 cw2 N s.
  repeat split.
  - apply step07_pair_zero.
  - apply step07_gateaux_variation.
  - apply step07_variation_zero.
  - apply step07_kernel_span.
Qed.
