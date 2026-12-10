From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0033_ngq_step05_trace_Q_parameters :
  forall (kc1 kc2 ka1 ka2 qw1 qw2 qp1 qp2 G11 G12 G22 : R),
    (kc1 * kc1 * qw1 * qw1 * G11 +
     kc1 * kc2 * qw1 * qw2 * G12 +
     kc2 * kc1 * qw2 * qw1 * G12 +
     kc2 * kc2 * qw2 * qw2 * G22) +
    (ka1 * ka1 * qp1 * qp1 * G11 +
     ka1 * ka2 * qp1 * qp2 * G12 +
     ka2 * ka1 * qp2 * qp1 * G12 +
     ka2 * ka2 * qp2 * qp2 * G22) +
    2 * (kc1 * ka1 * qw1 * qp1 * G11 +
         kc1 * ka2 * qw1 * qp2 * G12 +
         kc2 * ka1 * qw2 * qp1 * G12 +
         kc2 * ka2 * qw2 * qp2 * G22)
    =
    (kc1 * qw1 + ka1 * qp1) * (kc1 * qw1 + ka1 * qp1) * G11 +
    (kc1 * qw1 + ka1 * qp1) * (kc2 * qw2 + ka2 * qp2) * G12 +
    (kc2 * qw2 + ka2 * qp2) * (kc1 * qw1 + ka1 * qp1) * G12 +
    (kc2 * qw2 + ka2 * qp2) * (kc2 * qw2 + ka2 * qp2) * G22.
Proof.
  intros.
  ring.
Qed.
