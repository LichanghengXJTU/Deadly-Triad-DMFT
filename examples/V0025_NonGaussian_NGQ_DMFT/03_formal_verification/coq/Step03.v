From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0025_ngq_step03_fourier_trace_split :
  forall (Ndim Mdim Bbatch etaW etaPi gamma rho
          wcur wnext thpicur thpinext thmucur thmunext
          ThatW ThatThpi ThatThmu Delt ThatDel rsc
          phi phip psi Fhat Fnext Ftr inext
          tau bmu bpi ThatTau Fw Fpi : R),
  ThatW * (wnext - wcur - etaW * Fw * phi / (Bbatch * sqrt Ndim))
  + ThatThpi * (thpinext - thpicur - etaPi * Fpi * psi / (Bbatch * sqrt Mdim))
  + ThatThmu * (thmunext - thmucur)
  + ThatDel * (Delt - rsc - gamma * wcur * phip / sqrt Ndim
                + wcur * phi / sqrt Ndim)
  + ThatTau * (tau - bmu + bpi + (thpicur - thmucur) * psi / sqrt Mdim)
  + Fhat * (Fnext - inext - gamma * rho * Ftr)
  =
  (ThatW * wnext - ThatW * wcur
   + ThatThpi * thpinext - ThatThpi * thpicur
   + ThatThmu * thmunext - ThatThmu * thmucur
   + ThatDel * Delt - ThatDel * rsc
   + ThatTau * tau - ThatTau * bmu + ThatTau * bpi
   + Fhat * Fnext - Fhat * inext - gamma * rho * Ftr * Fhat)
  +
  ((ThatDel * wcur / sqrt Ndim
    - etaW * ThatW * Fw / (Bbatch * sqrt Ndim)) * phi
   + (- gamma * ThatDel * wcur / sqrt Ndim) * phip
   + (ThatTau * (thpicur - thmucur) / sqrt Mdim
      - etaPi * ThatThpi * Fpi / (Bbatch * sqrt Mdim)) * psi).
Proof.
  intros.
  unfold Rdiv.
  ring.
Qed.
