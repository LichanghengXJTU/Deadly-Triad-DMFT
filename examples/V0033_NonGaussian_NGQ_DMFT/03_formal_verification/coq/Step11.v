From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
Open Scope R_scope.

Theorem v0033_ngq_step11_cramer_quenched_and_gram_isometry :
  forall (lam c1 c2 c3 : R)
         (k11 k12 k21 k22 m11 m12 m21 m22
          p11 p12 p21 p22 n11 n12 n21 n22 : R),
    ( exp (lam * c1) /
        (exp (lam * c1) + exp (lam * c2) + exp (lam * c3)) +
      exp (lam * c2) /
        (exp (lam * c1) + exp (lam * c2) + exp (lam * c3)) +
      exp (lam * c3) /
        (exp (lam * c1) + exp (lam * c2) + exp (lam * c3)) = 1 )
    /\
    ( (k11 * m11 + k12 * m21) * (n11 * p11 + n12 * p12) +
      (k11 * m12 + k12 * m22) * (n11 * p21 + n12 * p22) +
      (k21 * m11 + k22 * m21) * (n21 * p11 + n22 * p12) +
      (k21 * m12 + k22 * m22) * (n21 * p21 + n22 * p22)
      =
      (((k11 * m11 + k12 * m21) * p11 +
        (k11 * m12 + k12 * m22) * p21) * n11 +
       ((k11 * m11 + k12 * m21) * p12 +
        (k11 * m12 + k12 * m22) * p22) * n12 +
       ((k21 * m11 + k22 * m21) * p11 +
        (k21 * m12 + k22 * m22) * p21) * n21 +
       ((k21 * m11 + k22 * m21) * p12 +
        (k21 * m12 + k22 * m22) * p22) * n22) ).
Proof.
  intros.
  split.
  - assert (H1 : 0 < exp (lam * c1)).
    { apply exp_pos. }
    assert (H2 : 0 < exp (lam * c2)).
    { apply exp_pos. }
    assert (H3 : 0 < exp (lam * c3)).
    { apply exp_pos. }
    assert (Hd : exp (lam * c1) + exp (lam * c2) + exp (lam * c3) <> 0).
    { apply Rgt_not_eq. lra. }
    field; repeat split; try lra; try exact Hd; try (apply Rgt_not_eq; lra).
  - ring.
Qed.
