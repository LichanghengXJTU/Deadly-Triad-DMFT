From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0017_step06_macro_action_three_part_split :
  forall (B c Kww Kpp Kmm Kwp Kwm Kpm W P Mhat w z hD hT
          Fw Fp Fmu LH LU LQ LQp LQu HDDhat UwDhat Qwwhat Qpphat Qmmhat : R),
  B * (
    c * ((Kww * (Fw ^ 2)) * (W ^ 2) +
         (Kpp * (Fp ^ 2)) * (P ^ 2) +
         (Kmm * (Fmu ^ 2)) * (Mhat ^ 2) +
         2 * (Kwp * Fw * Fp) * W * P +
         2 * (Kwm * Fw * Fmu) * W * Mhat +
         2 * (Kpm * Fp * Fmu) * P * Mhat) +
    (LH * ((Kww * (hD ^ 2)) - HDDhat) +
     LU * (((- Kww) * Fw * hD) - UwDhat) +
     LQ * ((Kww * (Fw ^ 2)) - Qwwhat) +
     LQp * ((Kpp * (Fp ^ 2)) - Qpphat) +
     LQu * ((Kmm * (Fmu ^ 2)) - Qmmhat))
  ) +
  B * (
    c * (2 * (((- Kww) * Fw * hD)) * W * w +
         2 * (((- Kwp) * Fw * hT)) * W * z +
         2 * (((- Kwp) * hD * Fp)) * P * w +
         2 * (((- Kpp) * Fp * hT)) * P * z +
         2 * (((- Kwm) * hD * Fmu)) * Mhat * w +
         2 * (((- Kpm) * hT * Fmu)) * Mhat * z) -
    (LH * ((Kww * (hD ^ 2)) - HDDhat) +
     LU * (((- Kww) * Fw * hD) - UwDhat) +
     LQ * ((Kww * (Fw ^ 2)) - Qwwhat) +
     LQp * ((Kpp * (Fp ^ 2)) - Qpphat) +
     LQu * ((Kmm * (Fmu ^ 2)) - Qmmhat))
  ) +
  B * (
    c * ((Kww * (hD ^ 2)) * (w ^ 2) +
         2 * (Kwp * hD * hT) * w * z +
         (Kpp * (hT ^ 2)) * (z ^ 2))
  ) =
  c * B * (
    (Kww * (Fw ^ 2)) * (W ^ 2) +
    (Kpp * (Fp ^ 2)) * (P ^ 2) +
    (Kmm * (Fmu ^ 2)) * (Mhat ^ 2) +
    2 * (Kwp * Fw * Fp) * W * P +
    2 * (Kwm * Fw * Fmu) * W * Mhat +
    2 * (Kpm * Fp * Fmu) * P * Mhat +
    2 * (((- Kww) * Fw * hD)) * W * w +
    2 * (((- Kwp) * Fw * hT)) * W * z +
    2 * (((- Kwp) * hD * Fp)) * P * w +
    2 * (((- Kpp) * Fp * hT)) * P * z +
    2 * (((- Kwm) * hD * Fmu)) * Mhat * w +
    2 * (((- Kpm) * hT * Fmu)) * Mhat * z +
    (Kww * (hD ^ 2)) * (w ^ 2) +
    2 * (Kwp * hD * hT) * w * z +
    (Kpp * (hT ^ 2)) * (z ^ 2)).
Proof.
  intros.
  ring.
Qed.
