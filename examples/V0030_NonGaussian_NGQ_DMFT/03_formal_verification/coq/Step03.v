From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0030_ngq_step03_fourier_trace_split :
  forall (Fhat Fnext inext gamma rho Ftr Deltahat Dcur rr ww wwhat
          phiCur phiNext tauhat taucur bpi bmu thetaPiCur thetaMuCur psiCur
          thetaPiHat thetaMuHat wNext wCur thetaPiNext thetaMuNext
          cw cp fstar Mdim sigpi Ract sM_inv sig_inv : R),
  Fhat * (Fnext - inext - gamma * rho * Ftr)
  + Deltahat * (Dcur - rr - gamma * ww * phiNext + ww * phiCur)
  + tauhat * (taucur - (bpi + thetaPiCur * psiCur * sM_inv)
                    + (bmu + thetaMuCur * psiCur * sM_inv))
  + wwhat * (wNext - wCur)
  - wwhat * cw * fstar * rho * Dcur * phiCur
  + thetaPiHat * (thetaPiNext - thetaPiCur)
  - thetaPiHat * cp * Ftr * rho * Dcur * Ract * sig_inv * psiCur
  + thetaMuHat * (thetaMuNext - thetaMuCur)
  =
  (Fhat * (Fnext - inext - gamma * rho * Ftr)
   + Deltahat * (Dcur - rr)
   + tauhat * (taucur - bpi + bmu)
   + wwhat * (wNext - wCur)
   + thetaPiHat * (thetaPiNext - thetaPiCur)
   + thetaMuHat * (thetaMuNext - thetaMuCur))
  + ((Deltahat * ww - wwhat * cw * fstar * rho * Dcur) * phiCur
     + (- gamma * Deltahat * ww) * phiNext
     + (- tauhat * (thetaPiCur - thetaMuCur) * sM_inv
        - thetaPiHat * cp * Ftr * rho * Dcur * Ract * sig_inv) * psiCur).
Proof.
  intros.
  ring.
Qed.
