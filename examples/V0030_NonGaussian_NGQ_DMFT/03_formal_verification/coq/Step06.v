From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition v0030_Qinv_h_w (qww qwp qpp hw hp : R) : R :=
  (qpp * hw - qwp * hp) / (qww * qpp - qwp ^ 2).

Definition v0030_Qinv_h_p (qww qwp qpp hw hp : R) : R :=
  ((- qwp) * hw + qww * hp) / (qww * qpp - qwp ^ 2).

Lemma v0030_ngq_step06_weighted_macro_split_core :
  forall qww qwp qpp hw hp jw jp P mw mp : R,
    qww * mw + qwp * mp = hw ->
    qwp * mw + qpp * mp = hp ->
    (P / 2) * (qww * (jw - mw) ^ 2 + qpp * (jp - mp) ^ 2)
      + P * qwp * (jw - mw) * (jp - mp)
      - (P / 2) * (hw * mw + hp * mp)
    =
    (P / 2) * (qww * jw ^ 2 + 2 * qwp * jw * jp + qpp * jp ^ 2)
      - P * (hw * jw + hp * jp).
Proof.
  intros qww qwp qpp hw hp jw jp P mw mp Hh1 Hh2.
  rewrite <- Hh1.
  rewrite <- Hh2.
  field; lra.
Qed.

Lemma v0030_Qinv_h_w_eq :
  forall qww qwp qpp hw hp : R,
    qww * qpp - qwp ^ 2 <> 0 ->
    qww * v0030_Qinv_h_w qww qwp qpp hw hp
      + qwp * v0030_Qinv_h_p qww qwp qpp hw hp = hw.
Proof.
  intros qww qwp qpp hw hp Hdet.
  unfold v0030_Qinv_h_w, v0030_Qinv_h_p.
  field; lra.
Qed.

Lemma v0030_Qinv_h_p_eq :
  forall qww qwp qpp hw hp : R,
    qww * qpp - qwp ^ 2 <> 0 ->
    qwp * v0030_Qinv_h_w qww qwp qpp hw hp
      + qpp * v0030_Qinv_h_p qww qwp qpp hw hp = hp.
Proof.
  intros qww qwp qpp hw hp Hdet.
  unfold v0030_Qinv_h_w, v0030_Qinv_h_p.
  field; lra.
Qed.

Theorem v0030_ngq_step06_weighted_macro_split :
  forall qww qwp qpp hw hp jw jp P : R,
    qww * qpp - qwp ^ 2 <> 0 ->
    (P / 2) *
      (qww * (jw - v0030_Qinv_h_w qww qwp qpp hw hp) ^ 2
       + qpp * (jp - v0030_Qinv_h_p qww qwp qpp hw hp) ^ 2)
      + P * qwp *
        (jw - v0030_Qinv_h_w qww qwp qpp hw hp) *
        (jp - v0030_Qinv_h_p qww qwp qpp hw hp)
      - (P / 2) *
        (hw * v0030_Qinv_h_w qww qwp qpp hw hp
         + hp * v0030_Qinv_h_p qww qwp qpp hw hp)
    =
    (P / 2) * (qww * jw ^ 2 + 2 * qwp * jw * jp + qpp * jp ^ 2)
      - P * (hw * jw + hp * jp).
Proof.
  intros qww qwp qpp hw hp jw jp P Hdet.
  apply v0030_ngq_step06_weighted_macro_split_core with
    (mw := v0030_Qinv_h_w qww qwp qpp hw hp)
    (mp := v0030_Qinv_h_p qww qwp qpp hw hp).
  - apply v0030_Qinv_h_w_eq. exact Hdet.
  - apply v0030_Qinv_h_p_eq. exact Hdet.
Qed.
