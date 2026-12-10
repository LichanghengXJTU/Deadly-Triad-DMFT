From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition v0034_div (a b : R) : R := a / b.

Definition v0034_Jphi
  (Dhat w what etaw Fcur rho Delta Bbatch Ndim : R) : R :=
  v0034_div (Dhat * w) Ndim -
  v0034_div (what * etaw * Fcur * rho * Delta) (Bbatch * Ndim).

Definition v0034_Jphip
  (Dhat gamma w Ndim : R) : R :=
  (- v0034_div (Dhat * gamma * w) Ndim).

Definition v0034_Jpsi
  (tauhat thetapi thetamu Mdim thetapihat etapi fstar rho Delta Ract Bbatch sigpi2 : R) : R :=
  v0034_div (tauhat * (thetapi - thetamu)) Mdim -
  v0034_div (thetapihat * etapi * fstar * rho * Delta * Ract)
            (Bbatch * Mdim * sigpi2).

Definition v0034_StotLHS
  (Jw w Jpi thetapi Jmu thetamu JF Fcur Fhat Fnext inext gamma rho
   Dhat Delta reward tauhat tau bmu bpi what wnext etaw Bbatch Ndim Mdim
   phi phip psi thetapihat thetapiNext etapi fstar Ract sigpi2
   thetamuhat thetamuNext : R) : R :=
  Jw * w + Jpi * thetapi + Jmu * thetamu + JF * Fcur
  + Fhat * (Fnext - inext - gamma * rho * Fcur)
  + Dhat * (Delta - reward)
  + v0034_div (Dhat * w) Ndim * phi
  + (- v0034_div (Dhat * gamma * w) Ndim) * phip
  + tauhat * (tau - bmu + bpi)
  + v0034_div (tauhat * (thetapi - thetamu)) Mdim * psi
  + what * (wnext - w)
  + (- v0034_div (what * etaw * Fcur * rho * Delta) (Bbatch * Ndim)) * phi
  + thetapihat * (thetapiNext - thetapi)
  + (- v0034_div (thetapihat * etapi * fstar * rho * Delta * Ract)
                (Bbatch * Mdim * sigpi2)) * psi
  + thetamuhat * (thetamuNext - thetamu).

Definition v0034_SkinNGQ
  (Jw w Jpi thetapi Jmu thetamu JF Fcur Fhat Fnext inext gamma rho
   Dhat Delta reward tauhat tau bmu bpi what wnext thetapihat thetapiNext
   thetamuhat thetamuNext : R) : R :=
  Jw * w + Jpi * thetapi + Jmu * thetamu + JF * Fcur
  + Fhat * (Fnext - inext - gamma * rho * Fcur)
  + Dhat * (Delta - reward)
  + tauhat * (tau - bmu + bpi)
  + what * (wnext - w)
  + thetapihat * (thetapiNext - thetapi)
  + thetamuhat * (thetamuNext - thetamu).

Theorem v0034_ngq_step03_fourier_trace_split :
  forall
   (Jw w Jpi thetapi Jmu thetamu JF Fcur Fhat Fnext inext gamma rho
    Dhat Delta reward tauhat tau bmu bpi what wnext etaw Bbatch Ndim Mdim
    phi phip psi thetapihat thetapiNext etapi fstar Ract sigpi2
    thetamuhat thetamuNext : R),
  v0034_StotLHS Jw w Jpi thetapi Jmu thetamu JF Fcur Fhat Fnext inext gamma rho
    Dhat Delta reward tauhat tau bmu bpi what wnext etaw Bbatch Ndim Mdim
    phi phip psi thetapihat thetapiNext etapi fstar Ract sigpi2
    thetamuhat thetamuNext
  =
  v0034_SkinNGQ Jw w Jpi thetapi Jmu thetamu JF Fcur Fhat Fnext inext gamma rho
    Dhat Delta reward tauhat tau bmu bpi what wnext thetapihat thetapiNext
    thetamuhat thetamuNext
  + (v0034_Jphi Dhat w what etaw Fcur rho Delta Bbatch Ndim * phi
     + v0034_Jphip Dhat gamma w Ndim * phip
     + v0034_Jpsi tauhat thetapi thetamu Mdim thetapihat etapi fstar rho Delta Ract Bbatch sigpi2 * psi).
Proof.
  intros.
  unfold v0034_StotLHS, v0034_SkinNGQ, v0034_Jphi, v0034_Jphip, v0034_Jpsi.
  ring.
Qed.
