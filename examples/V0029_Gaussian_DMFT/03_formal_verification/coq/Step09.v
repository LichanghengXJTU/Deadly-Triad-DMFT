From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

(* Step 09 (V0029) certificate: eq22 tilted-Gaussian completion of squares
   combined with eq25 two-dimensional Gaussian Wick moments.
   (A) eq22 P1: importance-weight first-moment completion of squares.
   (B) eq22 P2: importance-weight second-moment completion of squares with
       the v_crit shift h := 2 * sig_mu ^ 2 - sig_pi ^ 2.
   (C) eq25: Wick contraction of Delta^2 * tau^2 with closed form
       (m_D^2 + C_DD) * (m_tau^2 + C_tautau)
         + 4 * m_D * m_tau * C_Dtau + 2 * C_Dtau^2.
   (D) positivity of h - 2 * C_tautau from C_tautau < h / 2. *)

Theorem v0029_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
    ( - xi ^ 2 / 2
        + ( - ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2 )
      = - (1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2 )
    /\ ( - xi ^ 2 / 2
           + 2 * ( - ((tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)) + xi ^ 2 / 2 )
         = - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
               * (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
           + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2) )
    /\ ( forall mD mtau Cdd Cdt Ctt : R,
           mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
             + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
           = (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt)
             + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2 )
    /\ ( forall h Ctt : R, 0 < h -> Ctt < h / 2 -> 0 < h - 2 * Ctt ).
Proof.
  intros sig_pi sig_mu tau xi Hpi Hmu Hh.
  split.
  - (* (A) eq22 P1 *)
    field; try assumption; try nra; try lra.
  - split.
    + (* (B) eq22 P2 *)
      field; try assumption; try nra; try lra.
    + split.
      * (* (C) eq25 Wick degree-4 mixed moment *)
        intros mD mtau Cdd Cdt Ctt.
        ring.
      * (* (D) h - 2 C_tautau > 0 *)
        intros h Ctt Hhpos Hclt.
        lra.
Qed.
