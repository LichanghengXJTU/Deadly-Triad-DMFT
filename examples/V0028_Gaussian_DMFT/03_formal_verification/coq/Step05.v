From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0028_step05_grouped_order_parameters :
  forall (HDD HDt Htt UwD UwT UpD UpT UmD UmT
          Qww Qwp Qpp Qwm Qpm Qmm
          kc ka gw gp hD hT bW bP bM : R),
    Qww = kc^2 * gw^2 ->
    Qwp = kc * ka * gw * gp ->
    Qpp = ka^2 * gp^2 ->
    Qwm = 0 ->
    Qpm = 0 ->
    Qmm = 0 ->
    (Qww + 2 * Qwp + Qpp + Qmm + 2 * Qwm + 2 * Qpm =
     (kc * gw)^2 + 2 * (kc * gw) * (ka * gp) + (ka * gp)^2) /\
    (-(1/2) * (HDD * hD^2 + 2 * HDt * hD * hT + Htt * hT^2 +
                2 * UwD * hD * bW + 2 * UwT * hT * bW +
                2 * UpD * hD * bP + 2 * UpT * hT * bP +
                2 * UmD * hD * bM + 2 * UmT * hT * bM +
                Qww * bW^2 + 2 * Qwp * bW * bP + 2 * Qwm * bW * bM +
                Qpp * bP^2 + 2 * Qpm * bP * bM + Qmm * bM^2) =
     -(1/2) * (HDD * hD^2 + 2 * HDt * hD * hT + Htt * hT^2 +
                2 * UwD * hD * bW + 2 * UwT * hT * bW +
                2 * UpD * hD * bP + 2 * UpT * hT * bP +
                2 * UmD * hD * bM + 2 * UmT * hT * bM +
                (kc^2 * gw^2) * bW^2 + 2 * (kc * ka * gw * gp) * bW * bP +
                2 * 0 * bW * bM + (ka^2 * gp^2) * bP^2 +
                2 * 0 * bP * bM + 0 * bM^2)).
Proof.
  intros HDD HDt Htt UwD UwT UpD UpT UmD UmT
         Qww Qwp Qpp Qwm Qpm Qmm
         kc ka gw gp hD hT bW bP bM
         Hww Hwp Hpp Hwm Hpm Hmm.
  split.
  - rewrite Hww, Hwp, Hpp, Hwm, Hpm, Hmm.
    ring.
  - rewrite Hww, Hwp, Hpp, Hwm, Hpm, Hmm.
    reflexivity.
Qed.
