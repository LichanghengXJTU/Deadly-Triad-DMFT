From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0036_ngq_step03_fourier_trace_split :
  forall (iUnit wHat wCur wNext thetaPiHat thetaPiCur thetaPiNext
          thetaMuHat thetaMuCur thetaMuNext etaHat etaCur etaNext
          Fhat Fnext inext gamma rho Ftr DeltaHat DeltaCur reward
          phiS phiNext tauHat tauCur etaW Bbatch sqrtN feta fetaNext etaPi
          sqrtM Ract sigpi2 psiS psiNext etaF : R),
    (
      (- iUnit) * wHat *
        (wNext - wCur - etaW / (Bbatch * sqrtN) * Ftr * rho * DeltaCur * phiS)
      - iUnit * thetaPiHat *
        (thetaPiNext - thetaPiCur -
         etaPi / (Bbatch * sqrtM) * feta * rho * DeltaCur * Ract / sigpi2 * psiS)
      - iUnit * thetaMuHat * (thetaMuNext - thetaMuCur)
      - iUnit * etaHat *
        (etaNext - etaCur -
         etaF / (Bbatch * sqrtM) * (inext + gamma * rho * feta - fetaNext) * psiNext)
      - iUnit * Fhat * (Fnext - inext - gamma * rho * Ftr)
      - iUnit * DeltaHat *
        (DeltaCur - reward - gamma * wCur * phiNext / sqrtN + wCur * phiS / sqrtN)
      - iUnit * tauHat *
        (tauCur - thetaMuCur * psiS / sqrtM + thetaPiCur * psiS / sqrtM)
    )
    =
    (
      (- iUnit) * wHat * (wNext - wCur)
      - iUnit * thetaPiHat * (thetaPiNext - thetaPiCur)
      - iUnit * thetaMuHat * (thetaMuNext - thetaMuCur)
      - iUnit * etaHat * (etaNext - etaCur)
      - iUnit * Fhat * (Fnext - inext - gamma * rho * Ftr)
      - iUnit * DeltaHat * (DeltaCur - reward)
      - iUnit * tauHat * tauCur
    )
    +
    (
      phiS * (iUnit * etaW / (Bbatch * sqrtN) * wHat * Ftr * rho * DeltaCur
              - iUnit * DeltaHat * wCur / sqrtN)
      + phiNext * (iUnit * gamma * DeltaHat * wCur / sqrtN)
      + psiS * (iUnit * etaPi / (Bbatch * sqrtM) * thetaPiHat * feta * rho * DeltaCur * Ract / sigpi2
                + iUnit * tauHat * thetaMuCur / sqrtM
                - iUnit * tauHat * thetaPiCur / sqrtM)
      + psiNext * (iUnit * etaF / (Bbatch * sqrtM) * etaHat *
                   (inext + gamma * rho * feta - fetaNext))
    ).
Proof.
  intros.
  unfold Rdiv.
  ring.
Qed.
