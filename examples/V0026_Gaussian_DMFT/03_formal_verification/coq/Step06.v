From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0026_step06_macro_action_three_part_split :
  forall (N B : nat) (S_kin PhiHat LQ LU LH Qhat Uhat Hhat qdev udev hdev cH : R),
    (0 < B)%nat ->
    qdev = 0 ->
    udev = 0 ->
    hdev = 0 ->
    (S_kin + 2 * (LQ * (Qhat + qdev) + LU * (Uhat + udev) - cH * LH * (Hhat + hdev)))
      + (PhiHat - (LQ * (Qhat + qdev) + LU * (Uhat + udev) - cH * LH * (Hhat + hdev)))
      + (- (LQ * Qhat + LU * Uhat - cH * LH * Hhat))
      = S_kin + PhiHat.
Proof.
  intros N B S_kin PhiHat LQ LU LH Qhat Uhat Hhat qdev udev hdev cH HB Hq Hu Hh.
  rewrite Hq.
  rewrite Hu.
  rewrite Hh.
  ring.
Qed.
