From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Lemma v0007_batch_noise_evolution :
  forall B P A Q bb : R,
    B <> 0 ->
    P + P * A + A * P + (1 / B) * (Q - bb) + ((B - 1) / B) * (A * P * A)
    = (1 + A) * P * (1 + A) + (1 / B) * (Q - bb - A * P * A).
Proof.
  intros B P A Q bb HB.
  assert (Hcoef : (B - 1) / B = 1 - 1 / B).
  { field; auto. }
  rewrite Hcoef.
  ring.
Qed.

Lemma v0007_batch_B1_reduction :
  forall P A Q bb : R,
    P + P * A + A * P + Q - bb
    = (1 + A) * P * (1 + A) + (Q - bb - A * P * A).
Proof.
  intros P A Q bb.
  ring.
Qed.

Lemma v0007_two_phase_total_covariance :
  forall p0 m0 m1 W0 W1 : R,
    p0 * (W0 + (m0 - (p0 * m0 + (1 - p0) * m1)) ^ 2)
    + (1 - p0) * (W1 + (m1 - (p0 * m0 + (1 - p0) * m1)) ^ 2)
    = p0 * (W0 + m0 ^ 2) + (1 - p0) * (W1 + m1 ^ 2)
      - (p0 * m0 + (1 - p0) * m1) ^ 2.
Proof.
  intros p0 m0 m1 W0 W1.
  ring.
Qed.

Lemma v0007_frobenius_gram_isometry :
  forall x1 x2 y1 y2 v11 v12 v21 v22 : R,
    (x1 * (v11 * y1 + v12 * y2) + x2 * (v21 * y1 + v22 * y2)) ^ 2
    = x1 * x1 * ((v11 * y1 + v12 * y2) * (v11 * y1 + v12 * y2))
      + x1 * x2 * ((v11 * y1 + v12 * y2) * (v21 * y1 + v22 * y2))
      + x2 * x1 * ((v21 * y1 + v22 * y2) * (v11 * y1 + v12 * y2))
      + x2 * x2 * ((v21 * y1 + v22 * y2) * (v21 * y1 + v22 * y2)).
Proof.
  intros x1 x2 y1 y2 v11 v12 v21 v22.
  ring.
Qed.

Theorem v0007_step10_closed_macro_evolution_and_symmetry :
  forall (B P A Q bb p0 m0 m1 W0 W1
          x1 x2 y1 y2 v11 v12 v21 v22 : R),
    B <> 0 ->
    (P + P * A + A * P + (1 / B) * (Q - bb) + ((B - 1) / B) * (A * P * A)
       = (1 + A) * P * (1 + A) + (1 / B) * (Q - bb - A * P * A)) /\
    (P + P * A + A * P + Q - bb
       = (1 + A) * P * (1 + A) + (Q - bb - A * P * A)) /\
    (p0 * (W0 + (m0 - (p0 * m0 + (1 - p0) * m1)) ^ 2)
       + (1 - p0) * (W1 + (m1 - (p0 * m0 + (1 - p0) * m1)) ^ 2)
     = p0 * (W0 + m0 ^ 2) + (1 - p0) * (W1 + m1 ^ 2)
       - (p0 * m0 + (1 - p0) * m1) ^ 2) /\
    ((x1 * (v11 * y1 + v12 * y2) + x2 * (v21 * y1 + v22 * y2)) ^ 2
     = x1 * x1 * ((v11 * y1 + v12 * y2) * (v11 * y1 + v12 * y2))
       + x1 * x2 * ((v11 * y1 + v12 * y2) * (v21 * y1 + v22 * y2))
       + x2 * x1 * ((v21 * y1 + v22 * y2) * (v11 * y1 + v12 * y2))
       + x2 * x2 * ((v21 * y1 + v22 * y2) * (v21 * y1 + v22 * y2))).
Proof.
  intros B P A Q bb p0 m0 m1 W0 W1 x1 x2 y1 y2 v11 v12 v21 v22 HB.
  repeat split.
  - apply v0007_batch_noise_evolution. exact HB.
  - apply v0007_batch_B1_reduction.
  - apply v0007_two_phase_total_covariance.
  - apply v0007_frobenius_gram_isometry.
Qed.
