From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0023_spair (h TH TU TQ : R) : R :=
  h * TH + TU + h * TQ.

Definition v0023_bilinear
  (Hww Hwp Hwm Hpp Hpm Hmm
   Uww Uwp Uwm Upw Upp Upm Umw Ump Umm
   Qww Qwp Qwm Qpp Qpm Qmm
   cw cpi cmu Xw Xp Xm Xhw Xhp Xhm : R) : R :=
  Hww * (cw * Xw) ^ 2
  + 2 * Hwp * (cw * Xw) * (cpi * Xp)
  + 2 * Hwm * (cw * Xw) * (cmu * Xm)
  + Hpp * (cpi * Xp) ^ 2
  + 2 * Hpm * (cpi * Xp) * (cmu * Xm)
  + Hmm * (cmu * Xm) ^ 2
  + 2 * (Uww * Xhw * (cw * Xw)
       + Uwp * Xhw * (cpi * Xp)
       + Uwm * Xhw * (cmu * Xm)
       + Upw * Xhp * (cw * Xw)
       + Upp * Xhp * (cpi * Xp)
       + Upm * Xhp * (cmu * Xm)
       + Umw * Xhm * (cw * Xw)
       + Ump * Xhm * (cpi * Xp)
       + Umm * Xhm * (cmu * Xm))
  + Qww * Xhw ^ 2
  + 2 * Qwp * Xhw * Xhp
  + 2 * Qwm * Xhw * Xhm
  + Qpp * Xhp ^ 2
  + 2 * Qpm * Xhp * Xhm
  + Qmm * Xhm ^ 2.

Definition v0023_sac (h TH TU TQ B : R) : R :=
  - (h * TH) - TU - (h * TQ) - h * B.

Definition v0023_sga (h B : R) : R :=
  - h * B.

Theorem v0023_step06_macro_action_three_part_split :
  forall (h Bbatch kw kpi kmu cw cpi cmu : R)
         (TH TU TQ : R)
         (Hww Hwp Hwm Hpp Hpm Hmm
          Uww Uwp Uwm Upw Upp Upm Umw Ump Umm
          Qww Qwp Qwm Qpp Qpm Qmm
          Xw Xp Xm Xhw Xhp Xhm Straj : R),
    h = (1 / 2) ->
    Bbatch > 0 ->
    cw = kw / sqrt Bbatch ->
    cpi = kpi / sqrt Bbatch ->
    cmu = 0 ->
    v0023_spair h TH TU TQ +
    v0023_sac h TH TU TQ
      (v0023_bilinear Hww Hwp Hwm Hpp Hpm Hmm
         Uww Uwp Uwm Upw Upp Upm Umw Ump Umm
         Qww Qwp Qwm Qpp Qpm Qmm
         cw cpi cmu Xw Xp Xm Xhw Xhp Xhm) +
    Straj =
    v0023_sga h
      (v0023_bilinear Hww Hwp Hwm Hpp Hpm Hmm
         Uww Uwp Uwm Upw Upp Upm Umw Ump Umm
         Qww Qwp Qwm Qpp Qpm Qmm
         cw cpi cmu Xw Xp Xm Xhw Xhp Xhm) +
    Straj.
Proof.
  intros.
  unfold v0023_spair, v0023_sac, v0023_sga.
  ring.
Qed.
