import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

theorem v0036_ngq_step03_fourier_trace_split
    (N M B : ℕ) (eta_w eta_pi eta_f sig_pi gamma : ℝ)
    (sN sM : ℝ) (hNs : sN^2 = (N:ℝ)) (hMs : sM^2 = (M:ℝ))
    (hB : (B:ℝ) ≠ 0) (hsN : sN ≠ 0) (hsM : sM ≠ 0) (hSig : sig_pi ≠ 0)
    (I wHat wCur wNext : ℝ)
    (thetaPiHat thetaPiCur thetaPiNext : ℝ)
    (thetaMuHat thetaMuCur thetaMuNext : ℝ)
    (etaHat etaCur etaNext : ℝ)
    (Fhat Fnext Ftr : ℝ)
    (rho DeltaHat DeltaCur : ℝ)
    (tauHat tauCur : ℝ)
    (phiS phiNext psiS psiNext : ℝ)
    (feta fetaNext iNext : ℝ)
    (Ract reward : ℝ) :
    (-I) * wHat * (wNext - wCur - (eta_w / ((B:ℝ) * sN)) * Ftr * rho * DeltaCur * phiS)
    - I * thetaPiHat * (thetaPiNext - thetaPiCur - (eta_pi / ((B:ℝ) * sM)) * feta * rho * DeltaCur * Ract / sig_pi^2 * psiS)
    - I * thetaMuHat * (thetaMuNext - thetaMuCur)
    - I * etaHat * (etaNext - etaCur - (eta_f / ((B:ℝ) * sM)) * (iNext + gamma * rho * feta - fetaNext) * psiNext)
    - I * Fhat * (Fnext - iNext - gamma * rho * Ftr)
    - I * DeltaHat * (DeltaCur - reward - gamma * wCur * phiNext / sN + wCur * phiS / sN)
    - I * tauHat * (tauCur - thetaMuCur * psiS / sM + thetaPiCur * psiS / sM)
    =
    (-I) * wHat * (wNext - wCur)
    - I * thetaPiHat * (thetaPiNext - thetaPiCur)
    - I * thetaMuHat * (thetaMuNext - thetaMuCur)
    - I * etaHat * (etaNext - etaCur)
    - I * Fhat * (Fnext - iNext - gamma * rho * Ftr)
    - I * DeltaHat * (DeltaCur - reward)
    - I * tauHat * tauCur
    + ( phiS * (I * (eta_w / ((B:ℝ) * sN)) * wHat * Ftr * rho * DeltaCur - I * DeltaHat * wCur / sN)
    + phiNext * (I * gamma * DeltaHat * wCur / sN)
    + psiS * (I * (eta_pi / ((B:ℝ) * sM)) * thetaPiHat * feta * rho * DeltaCur * Ract / sig_pi^2 + I * tauHat * thetaMuCur / sM - I * tauHat * thetaPiCur / sM)
    + psiNext * (I * (eta_f / ((B:ℝ) * sM)) * etaHat * (iNext + gamma * rho * feta - fetaNext)) ) := by
  have hBN : (B:ℝ) * sN ≠ 0 := mul_ne_zero hB hsN
  have hBM : (B:ℝ) * sM ≠ 0 := mul_ne_zero hB hsM
  have hSig2 : sig_pi^2 ≠ 0 := pow_ne_zero 2 hSig
  field_simp [hBN, hBM, hsN, hsM, hSig2]
  ring

end V0036Cert
