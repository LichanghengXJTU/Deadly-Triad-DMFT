From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0033_ngq_step10_frechet_covariance_evolution :
  forall (z11 z12 z21 z22 d11 d12 d21 d22 : R),
    (((z11 + d11) * (z11 + d11) + (z12 + d12) * (z12 + d12)) =
     ((z11 * z11 + z12 * z12) +
      (z11 * d11 + z12 * d12) +
      (d11 * z11 + d12 * z12) +
      (d11 * d11 + d12 * d12))) /\
    (((z11 + d11) * (z21 + d21) + (z12 + d12) * (z22 + d22)) =
     ((z11 * z21 + z12 * z22) +
      (z11 * d21 + z12 * d22) +
      (d11 * z21 + d12 * z22) +
      (d11 * d21 + d12 * d22))) /\
    (((z21 + d21) * (z21 + d21) + (z22 + d22) * (z22 + d22)) =
     ((z21 * z21 + z22 * z22) +
      (z21 * d21 + z22 * d22) +
      (d21 * z21 + d22 * z22) +
      (d21 * d21 + d22 * d22))) /\
    (((z21 + d21) * (z11 + d11) + (z22 + d22) * (z12 + d12)) =
     ((z21 * z11 + z22 * z12) +
      (z21 * d11 + z22 * d12) +
      (d21 * z11 + d22 * z12) +
      (d21 * d11 + d22 * d12))).
Proof.
  intros z11 z12 z21 z22 d11 d12 d21 d22.
  repeat split; ring.
Qed.
