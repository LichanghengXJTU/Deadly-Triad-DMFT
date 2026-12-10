From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0010_step04_gaussian_bilinear_expansion :
  forall (half Kvar Jcurr K11 K12 K13 K22 K23 K33 Lphi Lphip Lpsi : R),
    (exp (half * Kvar * Jcurr * Jcurr) *
     exp (- (half * Kvar * Jcurr * Jcurr))) *
    ((- half) *
       (Lphi * (K11 * Lphi + K12 * Lphip + K13 * Lpsi)
        + Lphip * (K12 * Lphi + K22 * Lphip + K23 * Lpsi)
        + Lpsi * (K13 * Lphi + K23 * Lphip + K33 * Lpsi)))
    =
    (- half) *
       (K11 * Lphi * Lphi + K22 * Lphip * Lphip + K33 * Lpsi * Lpsi
        + 2 * (K12 * Lphi * Lphip + K13 * Lphi * Lpsi + K23 * Lphip * Lpsi)).
Proof.
  intros.
  assert (Hexp : exp (half * Kvar * Jcurr * Jcurr) *
                 exp (- (half * Kvar * Jcurr * Jcurr)) = 1).
  { rewrite <- exp_plus.
    replace (half * Kvar * Jcurr * Jcurr +
             - (half * Kvar * Jcurr * Jcurr)) with 0 by ring.
    exact exp_0. }
  rewrite Hexp.
  ring.
Qed.
