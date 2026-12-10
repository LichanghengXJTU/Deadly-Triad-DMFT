From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0013_step04_gaussian_bilinear_expansion :
  forall (Kvar Jcurr g J1 J2 J3 J4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 : R),
    Kvar <> 0 ->
    (- (g ^ 2) / (2 * Kvar) - Jcurr * g =
     - ((g + Kvar * Jcurr) ^ 2) / (2 * Kvar) + (1 / 2) * Kvar * Jcurr ^ 2)
    /\
    (- (1 / 2) * (J1 ^ 2 * K11 + J2 ^ 2 * K22 + J3 ^ 2 * K33 + J4 ^ 2 * K44
                  + 2 * J1 * J2 * K12 + 2 * J1 * J3 * K13 + 2 * J1 * J4 * K14
                  + 2 * J2 * J3 * K23 + 2 * J2 * J4 * K24 + 2 * J3 * J4 * K34) =
     - (1 / 2) * (J1 ^ 2 * K11) - (1 / 2) * (J2 ^ 2 * K22)
     - (1 / 2) * (J3 ^ 2 * K33) - (1 / 2) * (J4 ^ 2 * K44)
     - (J1 * J2 * K12) - (J1 * J3 * K13) - (J1 * J4 * K14)
     - (J2 * J3 * K23) - (J2 * J4 * K24) - (J3 * J4 * K34)).
Proof.
  intros.
  split.
  - assert (H2 : 2 * Kvar <> 0) by nra.
    field; nra.
  - field; nra.
Qed.
