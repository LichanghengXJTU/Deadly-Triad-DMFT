From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0037_step06_macro_action_three_part_split :
  forall (cw cpi ceta LH LU LQ H Hbar U Ubar Q Qbridge Vweta Vetaeta Skin : R),
    (cw * LH * (H - Hbar) +
     cpi * LU * (U - Ubar) +
     ceta * LQ * (Q - (Qbridge + Vweta + Vetaeta))) +
    (- (cw * LH * (H - Hbar) +
        cpi * LU * (U - Ubar) +
        ceta * LQ * (Q - (Qbridge + Vweta + Vetaeta))) +
     (1 / 2) * (H + U + Q)) +
    Skin
    =
    Skin + (1 / 2) * (H + U + Q).
Proof.
  intros.
  field; lra.
Qed.
