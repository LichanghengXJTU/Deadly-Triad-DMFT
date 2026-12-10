From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Definition V0002_Step04_GaussianMGF (K J : R) : R :=
  exp ((1 / 2) * K * J ^ 2).

Theorem v0002_step04_gaussian_bilinear_expansion :
  forall (S_kin K_gauss K1 K2 K3 K4 K_psi J_phi J_phi_prime J_psi : R),
    V0002_Step04_GaussianMGF K_gauss (J_phi + J_psi) =
      V0002_Step04_GaussianMGF K_gauss J_phi *
      V0002_Step04_GaussianMGF K_gauss J_psi *
      exp (K_gauss * J_phi * J_psi)
    /\
    S_kin -
      (1 / 2) *
      (J_phi * (K1 * J_phi + K2 * J_phi_prime + 0 * J_psi) +
       J_phi_prime * (K3 * J_phi + K4 * J_phi_prime + 0 * J_psi) +
       J_psi * (0 * J_phi + 0 * J_phi_prime + K_psi * J_psi))
    =
    S_kin -
      (1 / 2) *
      (K1 * J_phi * J_phi + K2 * J_phi * J_phi_prime +
       K3 * J_phi_prime * J_phi + K4 * J_phi_prime * J_phi_prime +
       K_psi * J_psi * J_psi).
Proof.
  intros.
  split.
  - unfold V0002_Step04_GaussianMGF.
    replace ((1 / 2) * K_gauss * (J_phi + J_psi) ^ 2)
      with ((1 / 2) * K_gauss * J_phi ^ 2 +
            ((1 / 2) * K_gauss * J_psi ^ 2 +
             K_gauss * J_phi * J_psi))
      by (field; lra).
    rewrite exp_plus.
    rewrite exp_plus.
    ring.
  - field; lra.
Qed.
