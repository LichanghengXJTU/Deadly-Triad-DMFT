From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition v0002_step09_tilde_Ctt (h Ctt : R) : R :=
  h * Ctt / (h - 2 * Ctt).

Definition v0002_step09_tilde_Cdt (h Cdt Ctt : R) : R :=
  h * Cdt / (h - 2 * Ctt).

Definition v0002_step09_tilde_Cdd (h Cdd Cdt Ctt : R) : R :=
  Cdd + 2 * Cdt ^ 2 / (h - 2 * Ctt).

Definition v0002_step09_wick_two_d (mD mt Cdd Cdt Ctt : R) : R :=
  (mD ^ 2 + Cdd) * (mt ^ 2 + Ctt) + 4 * mD * mt * Cdt + 2 * Cdt ^ 2.

Theorem v0002_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu h tau xi Ctt Cdt Cdd mD mt : R),
    sig_pi <> 0 ->
    h = 2 * sig_mu ^ 2 - sig_pi ^ 2 ->
    h > 0 ->
    Ctt < h / 2 ->
    (
      - xi ^ 2 / 2 +
      (- ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2)
      = - (1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2
    ) /\
    (
      - xi ^ 2 / 2 +
      2 * (- ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2)
      = - (h / (2 * sig_pi ^ 2)) *
          (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h
    ) /\
    (
      (h - 2 * Ctt) * v0002_step09_tilde_Ctt h Ctt = h * Ctt
    ) /\
    (
      (h - 2 * Ctt) * v0002_step09_tilde_Cdt h Cdt Ctt = h * Cdt
    ) /\
    (
      (h - 2 * Ctt) *
        (v0002_step09_tilde_Cdd h Cdd Cdt Ctt - Cdd) = 2 * Cdt ^ 2
    ) /\
    (
      v0002_step09_wick_two_d mD mt
        (v0002_step09_tilde_Cdd h Cdd Cdt Ctt)
        (v0002_step09_tilde_Cdt h Cdt Ctt)
        (v0002_step09_tilde_Ctt h Ctt)
      =
      mD ^ 2 * mt ^ 2 +
      mD ^ 2 * v0002_step09_tilde_Ctt h Ctt +
      v0002_step09_tilde_Cdd h Cdd Cdt Ctt * mt ^ 2 +
      v0002_step09_tilde_Cdd h Cdd Cdt Ctt *
        v0002_step09_tilde_Ctt h Ctt +
      4 * mD * mt * v0002_step09_tilde_Cdt h Cdt Ctt +
      2 * (v0002_step09_tilde_Cdt h Cdt Ctt) ^ 2
    ).
Proof.
  intros sig_pi sig_mu h tau xi Ctt Cdt Cdd mD mt Hspi Hh Hhpos Hc.
  assert (Hmu_ne : sig_mu <> 0).
  { intro Hmu.
    rewrite Hmu in Hh.
    nra. }
  assert (Hspi_sq_ne : sig_pi ^ 2 <> 0).
  { intro Hs.
    apply Hspi.
    nra. }
  assert (Hmu_sq_ne : sig_mu ^ 2 <> 0).
  { intro Hs.
    apply Hmu_ne.
    nra. }
  assert (Hden_pos : 0 < h - 2 * Ctt).
  { lra. }
  assert (Hden_ne : h - 2 * Ctt <> 0).
  { lra. }
  subst h.
  assert (Hh_expr_ne : 2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0).
  { lra. }
  repeat split.
  - field; try assumption; nra.
  - field; try assumption; nra.
  - unfold v0002_step09_tilde_Ctt.
    field; try assumption; lra.
  - unfold v0002_step09_tilde_Cdt.
    field; try assumption; lra.
  - unfold v0002_step09_tilde_Cdd.
    field; try assumption; lra.
  - unfold v0002_step09_wick_two_d.
    ring.
Qed.
