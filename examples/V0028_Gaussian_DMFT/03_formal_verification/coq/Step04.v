From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Definition v0028_Kstar (x y delta : R) : R := 1 + x * y + delta.

Definition v0028_QGA3 (x1 x2 x3 J1 J2 J3 : R) : R :=
  J1 * (v0028_Kstar x1 x1 1 * J1
      + v0028_Kstar x1 x2 0 * J2
      + v0028_Kstar x1 x3 0 * J3)
+ J2 * (v0028_Kstar x2 x1 0 * J1
      + v0028_Kstar x2 x2 1 * J2
      + v0028_Kstar x2 x3 0 * J3)
+ J3 * (v0028_Kstar x3 x1 0 * J1
      + v0028_Kstar x3 x2 0 * J2
      + v0028_Kstar x3 x3 1 * J3).

Definition v0028_Qexpanded3 (x1 x2 x3 J1 J2 J3 : R) : R :=
  v0028_Kstar x1 x1 1 * J1 ^ 2
+ v0028_Kstar x2 x2 1 * J2 ^ 2
+ v0028_Kstar x3 x3 1 * J3 ^ 2
+ 2 * v0028_Kstar x1 x2 0 * J1 * J2
+ 2 * v0028_Kstar x1 x3 0 * J1 * J3
+ 2 * v0028_Kstar x2 x3 0 * J2 * J3.

Definition v0028_gauss_mgf (K J : R) : R :=
  exp (- (1 / 2) * (K * J * J)).

Definition v0028_gauss_mgf_inv (K J : R) : R :=
  exp ((1 / 2) * (K * J * J)).

Theorem v0028_step04_gaussian_bilinear_expansion :
  forall x1 x2 x3 J1 J2 J3 : R,
    - (1 / 2) * v0028_QGA3 x1 x2 x3 J1 J2 J3 =
      - (1 / 2) * v0028_Qexpanded3 x1 x2 x3 J1 J2 J3
    /\ (forall K J : R,
          v0028_gauss_mgf K J * v0028_gauss_mgf_inv K J = 1)
    /\ (forall x y delta : R,
          v0028_Kstar x y delta = v0028_Kstar y x delta)
    /\ (forall x : R, v0028_Kstar x x 1 = 2 + x ^ 2).
Proof.
  intros x1 x2 x3 J1 J2 J3.
  repeat split.
  - assert (H : v0028_QGA3 x1 x2 x3 J1 J2 J3 =
                v0028_Qexpanded3 x1 x2 x3 J1 J2 J3) by
      (unfold v0028_QGA3, v0028_Qexpanded3, v0028_Kstar; ring).
    rewrite H.
    reflexivity.
  - intros K J.
    unfold v0028_gauss_mgf, v0028_gauss_mgf_inv.
    rewrite <- exp_plus.
    replace (- (1 / 2) * (K * J * J) + (1 / 2) * (K * J * J))
      with 0 by field.
    apply exp_0.
  - intros x y delta.
    unfold v0028_Kstar.
    ring.
  - intros x.
    unfold v0028_Kstar.
    ring.
Qed.
