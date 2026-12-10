From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0028_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi mD mtau Cdd Cdt Ctt : R),
    sig_pi <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
    (((- (xi ^ 2) / 2) +
      2 * ((- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)) +
           (xi ^ 2) / 2)) =
      (- ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))) *
          (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
        (tau ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2)) /\
    (((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) +
        4 * mD * mtau * Cdt + 2 * Cdt ^ 2) =
      mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt +
        Cdd * mtau ^ 2 + Cdd * Ctt +
        4 * mD * mtau * Cdt + 2 * Cdt ^ 2).
Proof.
  intros sig_pi sig_mu tau xi mD mtau Cdd Cdt Ctt Hspi Hh.
  repeat split.
  - assert (Hs2 : sig_pi ^ 2 <> 0).
    { intros Hzero. apply Hspi. nra. }
    assert (H2s2 : 2 * sig_pi ^ 2 <> 0).
    { intros Hzero. apply Hs2. lra. }
    assert (Hq : 2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0) by exact Hh.
    field; try exact H2s2; try exact Hq; nra.
  - nra.
Qed.
