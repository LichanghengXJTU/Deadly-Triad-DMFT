From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition v0025_step06_delta_R (r m_mu m_pi sig_mu xi : R) : R :=
  r - m_mu + m_pi - sig_mu * xi.

Definition v0025_step06_pair (B Qww Qpp : R) : R :=
  (B / 2) * (Qww + Qpp).

Definition v0025_step06_ac (B Qwp dTheta sumLRdR : R) : R :=
  B * Qwp + dTheta + sumLRdR.

Definition v0025_step06_traj_total (sumLogP dTheta sumLRdR : R) : R :=
  - sumLogP - dTheta - sumLRdR.

Definition v0025_step06_ga (B Qww Qwp Qpp sumLogP : R) : R :=
  (B / 2) * (Qww + 2 * Qwp + Qpp) - sumLogP.

Theorem v0025_ngq_step06_weighted_macro_split :
  forall (B Qww Qwp Qpp dTheta sumLRdR sumLogP : R),
    v0025_step06_pair B Qww Qpp
    + v0025_step06_ac B Qwp dTheta sumLRdR
    + v0025_step06_traj_total sumLogP dTheta sumLRdR
    = v0025_step06_ga B Qww Qwp Qpp sumLogP.
Proof.
  intros B Qww Qwp Qpp dTheta sumLRdR sumLogP.
  unfold v0025_step06_pair, v0025_step06_ac,
         v0025_step06_traj_total, v0025_step06_ga.
  field; lra.
Qed.
