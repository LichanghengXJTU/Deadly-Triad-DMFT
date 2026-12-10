From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Definition v0017_h (sig_pi sig_mu : R) : R :=
  2 * sig_mu ^ 2 - sig_pi ^ 2.

Definition v0017_wick_contractions
    (mu_D mu_tau C_DD C_Dt C_tt : R) : R :=
  mu_D ^ 2 * mu_tau ^ 2
  + mu_D ^ 2 * C_tt
  + C_DD * mu_tau ^ 2
  + C_DD * C_tt
  + 4 * mu_D * mu_tau * C_Dt
  + 2 * C_Dt ^ 2.

Theorem v0017_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi mu_D mu_tau C_DD C_Dt C_tt : R),
    sig_pi <> 0 ->
    v0017_h sig_pi sig_mu <> 0 ->
    (- xi ^ 2 / 2
       + 2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)
              + xi ^ 2 / 2)
       = - (v0017_h sig_pi sig_mu / (2 * sig_pi ^ 2)) *
             (xi + (2 * sig_mu / v0017_h sig_pi sig_mu) * tau) ^ 2
         + tau ^ 2 / v0017_h sig_pi sig_mu)
    /\
    (v0017_wick_contractions mu_D mu_tau C_DD C_Dt C_tt
       = (mu_D ^ 2 + C_DD) * (mu_tau ^ 2 + C_tt)
         + 4 * mu_D * mu_tau * C_Dt
         + 2 * C_Dt ^ 2).
Proof.
  intros sig_pi sig_mu tau xi mu_D mu_tau C_DD C_Dt C_tt Hspi Hh.
  split.
  - unfold v0017_h in *.
    field; repeat split; try exact Hh; try exact Hspi; nra.
  - unfold v0017_wick_contractions.
    ring.
Qed.
