From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition v0024_S_compact
  (S_kin HDD HDt Htt D1 Dt UwD Uwt UpiD Upit UmuD Umut
   Xw Xpi Xmu Qww Qwp Qwmu Qpp Qpimu Qmumu : R) : R :=
  S_kin - (1 / 2) *
    (D1 * (HDD * D1 + HDt * Dt) +
     Dt * (HDt * D1 + Htt * Dt) -
     2 * (Xw * (UwD * D1 + Uwt * Dt) +
          Xpi * (UpiD * D1 + Upit * Dt) +
          Xmu * (UmuD * D1 + Umut * Dt)) +
     (Xw * (Qww * Xw + Qwp * Xpi + Qwmu * Xmu) +
      Xpi * (Qwp * Xw + Qpp * Xpi + Qpimu * Xmu) +
      Xmu * (Qwmu * Xw + Qpimu * Xpi + Qmumu * Xmu))).

Definition v0024_S_grouped
  (S_kin HDD HDt Htt D1 Dt UwD Uwt UpiD Upit UmuD Umut
   Xw Xpi Xmu Qww Qwp Qwmu Qpp Qpimu Qmumu : R) : R :=
  S_kin - (1 / 2) *
    (HDD * D1 * D1 + 2 * HDt * D1 * Dt + Htt * Dt * Dt +
     Qww * Xw * Xw + 2 * Qwp * Xw * Xpi + 2 * Qwmu * Xw * Xmu +
     Qpp * Xpi * Xpi + 2 * Qpimu * Xpi * Xmu + Qmumu * Xmu * Xmu -
     2 * UwD * Xw * D1 - 2 * Uwt * Xw * Dt -
     2 * UpiD * Xpi * D1 - 2 * Upit * Xpi * Dt -
     2 * UmuD * Xmu * D1 - 2 * Umut * Xmu * Dt).

Lemma v0024_grouping_core :
  forall HDD HDt Htt D1 Dt UwD Uwt UpiD Upit UmuD Umut
         Xw Xpi Xmu Qww Qwp Qwmu Qpp Qpimu Qmumu : R,
    D1 * (HDD * D1 + HDt * Dt) +
    Dt * (HDt * D1 + Htt * Dt) -
    2 * (Xw * (UwD * D1 + Uwt * Dt) +
         Xpi * (UpiD * D1 + Upit * Dt) +
         Xmu * (UmuD * D1 + Umut * Dt)) +
    (Xw * (Qww * Xw + Qwp * Xpi + Qwmu * Xmu) +
     Xpi * (Qwp * Xw + Qpp * Xpi + Qpimu * Xmu) +
     Xmu * (Qwmu * Xw + Qpimu * Xpi + Qmumu * Xmu))
    =
    HDD * D1 * D1 + 2 * HDt * D1 * Dt + Htt * Dt * Dt +
    Qww * Xw * Xw + 2 * Qwp * Xw * Xpi + 2 * Qwmu * Xw * Xmu +
    Qpp * Xpi * Xpi + 2 * Qpimu * Xpi * Xmu + Qmumu * Xmu * Xmu -
    2 * UwD * Xw * D1 - 2 * Uwt * Xw * Dt -
    2 * UpiD * Xpi * D1 - 2 * Upit * Xpi * Dt -
    2 * UmuD * Xmu * D1 - 2 * Umut * Xmu * Dt.
Proof.
  intros.
  ring.
Qed.

Definition v0024_Q_sub
  (Kww Kwp Kwmu Kpp Kpimu Kmumu Gw Gpi kc ka : R) : R :=
  (kc * Gw) * (Kww * (kc * Gw) + Kwp * (ka * Gpi) + Kwmu * 0) +
  (ka * Gpi) * (Kwp * (kc * Gw) + Kpp * (ka * Gpi) + Kpimu * 0) +
  0 * (Kwmu * (kc * Gw) + Kpimu * (ka * Gpi) + Kmumu * 0).

Definition v0024_Q_group
  (Kww Kwp Kwmu Kpp Kpimu Kmumu Gw Gpi kc ka : R) : R :=
  kc * kc * (Kww * Gw * Gw) +
  kc * ka * (2 * Kwp * Gw * Gpi) +
  ka * ka * (Kpp * Gpi * Gpi).

Lemma v0024_Q_scaling_core :
  forall Kww Kwp Kwmu Kpp Kpimu Kmumu Gw Gpi kc ka : R,
    v0024_Q_sub Kww Kwp Kwmu Kpp Kpimu Kmumu Gw Gpi kc ka =
    v0024_Q_group Kww Kwp Kwmu Kpp Kpimu Kmumu Gw Gpi kc ka.
Proof.
  intros.
  unfold v0024_Q_sub, v0024_Q_group.
  ring.
Qed.

Theorem v0024_step05_grouped_order_parameters :
  forall S_kin HDD HDt Htt D1 Dt UwD Uwt UpiD Upit UmuD Umut
         Xw Xpi Xmu Qww Qwp Qwmu Qpp Qpimu Qmumu
         Kww Kwp Kwmu Kpp Kpimu Kmumu Gw Gpi kc ka : R,
    (v0024_S_compact S_kin HDD HDt Htt D1 Dt UwD Uwt UpiD Upit UmuD Umut
      Xw Xpi Xmu Qww Qwp Qwmu Qpp Qpimu Qmumu =
     v0024_S_grouped S_kin HDD HDt Htt D1 Dt UwD Uwt UpiD Upit UmuD Umut
      Xw Xpi Xmu Qww Qwp Qwmu Qpp Qpimu Qmumu) /\
    (v0024_Q_sub Kww Kwp Kwmu Kpp Kpimu Kmumu Gw Gpi kc ka =
     v0024_Q_group Kww Kwp Kwmu Kpp Kpimu Kmumu Gw Gpi kc ka).
Proof.
  intros.
  split.
  - unfold v0024_S_compact, v0024_S_grouped.
    rewrite v0024_grouping_core.
    reflexivity.
  - apply v0024_Q_scaling_core.
Qed.
