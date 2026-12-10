From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0012_step04_gaussian_bilinear_expansion :
  and
    (forall (Kvar J g : R),
      Kvar <> 0 ->
      - (g * g / (2 * Kvar)) - J * g =
      (1 / 2) * Kvar * (J * J) -
      ((g + J * Kvar) * (g + J * Kvar)) / (2 * Kvar))
    (forall (S_kin G11 G12 G13 G14 G22 G23 G24 G33 G34 G44 J1 J2 J3 J4 : R),
      S_kin - (1 / 2) *
        (G11 * J1 * J1 + G12 * J1 * J2 + G13 * J1 * J3 + G14 * J1 * J4 +
         G12 * J2 * J1 + G22 * J2 * J2 + G23 * J2 * J3 + G24 * J2 * J4 +
         G13 * J3 * J1 + G23 * J3 * J2 + G33 * J3 * J3 + G34 * J3 * J4 +
         G14 * J4 * J1 + G24 * J4 * J2 + G34 * J4 * J3 + G44 * J4 * J4)
      =
      S_kin - (1 / 2) *
        (G11 * J1 * J1 + 2 * G12 * J1 * J2 + 2 * G13 * J1 * J3 +
         2 * G14 * J1 * J4 + G22 * J2 * J2 + 2 * G23 * J2 * J3 +
         2 * G24 * J2 * J4 + G33 * J3 * J3 + 2 * G34 * J3 * J4 +
         G44 * J4 * J4)).
Proof.
  split.
  - intros Kvar J g HK.
    field; lra.
  - intros S_kin G11 G12 G13 G14 G22 G23 G24 G33 G34 G44 J1 J2 J3 J4.
    replace
      (G11 * J1 * J1 + G12 * J1 * J2 + G13 * J1 * J3 + G14 * J1 * J4 +
       G12 * J2 * J1 + G22 * J2 * J2 + G23 * J2 * J3 + G24 * J2 * J4 +
       G13 * J3 * J1 + G23 * J3 * J2 + G33 * J3 * J3 + G34 * J3 * J4 +
       G14 * J4 * J1 + G24 * J4 * J2 + G34 * J4 * J3 + G44 * J4 * J4)
    with
      (G11 * J1 * J1 + 2 * G12 * J1 * J2 + 2 * G13 * J1 * J3 +
       2 * G14 * J1 * J4 + G22 * J2 * J2 + 2 * G23 * J2 * J3 +
       2 * G24 * J2 * J4 + G33 * J3 * J3 + 2 * G34 * J3 * J4 +
       G44 * J4 * J4)
    by ring.
    reflexivity.
Qed.
