From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Theorem v0013_step09_tilted_gaussian_and_wick_moments :
  forall (sig_mu sig_pi tau xi h : R),
    sig_pi <> 0 ->
    h <> 0 ->
    h = 2 * sig_mu ^ 2 - sig_pi ^ 2 ->
    ( - (xi ^ 2) / 2
      + 2 * ( - ((sig_mu * xi + tau) ^ 2) / (2 * sig_pi ^ 2)
              + (xi ^ 2) / 2)
      = - (h / (2 * sig_pi ^ 2))
            * (xi + (2 * sig_mu / h) * tau) ^ 2
          + tau ^ 2 / h )
    /\
    (forall (muD muTau Cdd Cdt Ctt : R),
      muD ^ 2 * muTau ^ 2 + muD ^ 2 * Ctt
      + Cdd * muTau ^ 2 + Cdd * Ctt
      + 4 * muD * muTau * Cdt + 2 * Cdt ^ 2
      =
      (muD ^ 2 + Cdd) * (muTau ^ 2 + Ctt)
      + 4 * muD * muTau * Cdt + 2 * Cdt ^ 2).
Proof.
  intros sig_mu sig_pi tau xi h Hsp Hh Hhdef.
  split.
  - rewrite Hhdef.
    rewrite Hhdef in Hh.
    assert (Hsp2 : sig_pi ^ 2 <> 0).
    { intro Hsq. apply Hsp. nra. }
    assert (Hspden : 2 * sig_pi ^ 2 <> 0).
    { intro Hden. apply Hsp2. nra. }
    field; try exact Hsp; try exact Hh; try exact Hsp2; try exact Hspden; nra.
  - intros muD muTau Cdd Cdt Ctt.
    ring.
Qed.
