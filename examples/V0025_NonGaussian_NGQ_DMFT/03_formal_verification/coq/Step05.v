From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0025_ngq_step05_trace_Q_parameters :
  forall (kc ka rho1 delta1 ratio1 rho2 delta2 ratio2 : R),
    (((kc * rho1 * delta1) ^ 2 + (kc * rho2 * delta2) ^ 2) / 2)
    + 2 * ((((kc * rho1 * delta1) * (ka * rho1 * delta1 * ratio1))
            + ((kc * rho2 * delta2) * (ka * rho2 * delta2 * ratio2))) / 2)
    + (((ka * rho1 * delta1 * ratio1) ^ 2
        + (ka * rho2 * delta2 * ratio2) ^ 2) / 2)
    =
    ((((kc * rho1 * delta1) + (ka * rho1 * delta1 * ratio1)) ^ 2
      + ((kc * rho2 * delta2) + (ka * rho2 * delta2 * ratio2)) ^ 2) / 2).
Proof.
  intros.
  field; lra.
Qed.
