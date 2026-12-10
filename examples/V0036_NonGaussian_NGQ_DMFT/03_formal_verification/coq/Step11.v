From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
Open Scope R_scope.

Theorem v0036_ngq_step11_cramer_quenched_and_gram_isometry :
  (forall tmax iv1 iv2 iv3 : R,
     exp (- (tmax * iv1)) /
       (exp (- (tmax * iv1)) + exp (- (tmax * iv2)) + exp (- (tmax * iv3))) +
     exp (- (tmax * iv2)) /
       (exp (- (tmax * iv1)) + exp (- (tmax * iv2)) + exp (- (tmax * iv3))) +
     exp (- (tmax * iv3)) /
       (exp (- (tmax * iv1)) + exp (- (tmax * iv2)) + exp (- (tmax * iv3))) = 1)
  /\
  (forall a b c d e f g h i j k l m n o p q r s t u v w x y : R,
     ((a * e + b * h) * (t * k + u * l + v * m) +
      (a * f + b * i) * (t * n + u * o + v * p) +
      (a * g + b * j) * (t * q + u * r + v * s) +
      (c * e + d * h) * (w * k + x * l + y * m) +
      (c * f + d * i) * (w * n + x * o + y * p) +
      (c * g + d * j) * (w * q + x * r + y * s)) =
     (((a * e + b * h) * k + (a * f + b * i) * n + (a * g + b * j) * q) * t +
      ((a * e + b * h) * l + (a * f + b * i) * o + (a * g + b * j) * r) * u +
      ((a * e + b * h) * m + (a * f + b * i) * p + (a * g + b * j) * s) * v +
      ((c * e + d * h) * k + (c * f + d * i) * n + (c * g + d * j) * q) * w +
      ((c * e + d * h) * l + (c * f + d * i) * o + (c * g + d * j) * r) * x +
      ((c * e + d * h) * m + (c * f + d * i) * p + (c * g + d * j) * s) * y)).
Proof.
  split.
  - intros tmax iv1 iv2 iv3.
    set (e1 := exp (- (tmax * iv1))).
    set (e2 := exp (- (tmax * iv2))).
    set (e3 := exp (- (tmax * iv3))).
    assert (H1 : 0 < e1) by (unfold e1; apply exp_pos).
    assert (H2 : 0 < e2) by (unfold e2; apply exp_pos).
    assert (H3 : 0 < e3) by (unfold e3; apply exp_pos).
    assert (Hsum : 0 < e1 + e2 + e3) by lra.
    assert (Hden : e1 + e2 + e3 <> 0) by (apply Rgt_not_eq; exact Hsum).
    field; repeat split; try lra; try exact Hden.
  - intros a b c d e f g h i j k l m n o p q r s t u v w x y.
    ring.
Qed.
