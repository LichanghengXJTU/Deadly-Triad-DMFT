From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0012_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau yD ytau Hratio : R)
         (xhw xhp xhm xhe xnw xnp xnm xne
          xw xpi xmu xeta dw dp dm de zw zp zm ze : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    Hdd <> 0 ->
    Hdt = Hdd * Hratio ->
    (
      ((Htt * (uD - yD) ^ 2 - 2 * Hdt * (uD - yD) * (utau - ytau)
        + Hdd * (utau - ytau) ^ 2) /
       (Hdd * Htt - Hdt ^ 2))
      =
      ((Hdd * ((utau - ytau) - Hratio * (uD - yD)) ^ 2
        + (Htt - Hdd * Hratio ^ 2) * (uD - yD) ^ 2) /
       (Hdd * Htt - Hdt ^ 2))
    )
    /\
    (
      (xhw * (xnw - xw) - xhw * dw - xhw * zw
       + xhp * (xnp - xpi) - xhp * dp - xhp * zp
       + xhm * (xnm - xmu) - xhm * dm - xhm * zm
       + xhe * (xne - xeta) - xhe * de - xhe * ze)
      =
      (xhw * (xnw - (xw + dw + zw))
       + xhp * (xnp - (xpi + dp + zp))
       + xhm * (xnm - (xmu + dm + zm))
       + xhe * (xne - (xeta + de + ze)))
    ).
Proof.
  intros Hdd Hdt Htt uD utau yD ytau Hratio
         xhw xhp xhm xhe xnw xnp xnm xne
         xw xpi xmu xeta dw dp dm de zw zp zm ze
         Hdet Hddnz Hratio_eq.
  repeat split.
  - assert (Hnum :
      Hdd * ((utau - ytau) - Hratio * (uD - yD)) ^ 2 +
      (Htt - Hdd * Hratio ^ 2) * (uD - yD) ^ 2 =
      Htt * (uD - yD) ^ 2 - 2 * Hdt * (uD - yD) * (utau - ytau)
      + Hdd * (utau - ytau) ^ 2).
    { rewrite Hratio_eq. ring. }
    rewrite Hnum.
    reflexivity.
  - ring.
Qed.
