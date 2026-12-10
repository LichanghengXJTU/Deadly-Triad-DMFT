From Coq Require Import Reals Lra.
Open Scope R_scope.

Theorem v0015_step06_macro_action_three_part_split :
  forall (B Acol Ahat DeltaA Lcoll Lhat SX
          Spair SAC StrajOne StrajSum SGAsum : R),
    B <> 0 ->
    DeltaA = Ahat - Acol ->
    Spair = Acol + Lcoll ->
    SAC = - Lcoll + Lhat + SX ->
    StrajOne = (1 / B) * (DeltaA - Lhat - SX) ->
    StrajSum = B * StrajOne ->
    SGAsum = Ahat ->
    Spair + SAC + StrajSum = SGAsum.
Proof.
  intros B Acol Ahat DeltaA Lcoll Lhat SX
         Spair SAC StrajOne StrajSum SGAsum
         HB HDelta HSpair HSAC HStrajOne HStrajSum HSGA.
  rewrite HSpair.
  rewrite HSAC.
  rewrite HStrajSum.
  rewrite HStrajOne.
  rewrite HDelta.
  rewrite HSGA.
  assert (Hmul :
    B * (1 / B * (Ahat - Acol - Lhat - SX)) =
    Ahat - Acol - Lhat - SX).
  { field; lra. }
  rewrite Hmul.
  ring.
Qed.
