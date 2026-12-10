import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step03_fourier_trace_split
    (B sig_pi eta_w eta_pi gamma sqrtN sqrtM : ℝ)
    (hB : B ≠ 0) (hSig : sig_pi ≠ 0) (hSqrtN : sqrtN ≠ 0) (hSqrtM : sqrtM ≠ 0)
    (Fhat Fnext inext Ftr rho : ℝ)
    (DeltaHat Delta r : ℝ)
    (w phiprime phi : ℝ)
    (TauHat tau m_mu m_pi : ℝ)
    (logP_sigma logP_mu : ℝ)
    (What wnext : ℝ)
    (ThetahatPi thetapiNext thetapi : ℝ)
    (ThetahatMu thetamuNext thetamu : ℝ)
    (Jw Jpi Jmu : ℝ)
    (Ract psi : ℝ) :
    Fhat * (Fnext - inext - gamma * rho * Ftr)
      + DeltaHat * (Delta - r - (gamma * w * phiprime) / sqrtN + (w * phi) / sqrtN)
      + TauHat * (tau - m_mu + m_pi)
      + ((1 / B) * What * (wnext - w))
      - (What * eta_w * rho * Delta * phi / (B * sqrtN))
      + ((1 / B) * ThetahatPi * (thetapiNext - thetapi))
      - (ThetahatPi * eta_pi * Ftr * rho * Delta * Ract * psi / (B * sqrtM * sig_pi ^ 2))
      + ((1 / B) * ThetahatMu * (thetamuNext - thetamu))
      + Jw * w + Jpi * thetapi + Jmu * thetamu
      - logP_sigma - logP_mu
    =
    (Fhat * (Fnext - inext - gamma * rho * Ftr)
      + DeltaHat * (Delta - r)
      + TauHat * (tau - m_mu + m_pi)
      + ((1 / B) * What * (wnext - w))
      + ((1 / B) * ThetahatPi * (thetapiNext - thetapi))
      + ((1 / B) * ThetahatMu * (thetamuNext - thetamu))
      + Jw * w + Jpi * thetapi + Jmu * thetamu
      - logP_sigma - logP_mu)
    + (((DeltaHat * w - (eta_w / B) * rho * Delta * What) * phi) / sqrtN)
    + (((- (gamma * DeltaHat * w)) * phiprime) / sqrtN)
    + ((((- (eta_pi / (B * sig_pi ^ 2))) * Ftr * rho * Delta * Ract * ThetahatPi) * psi) / sqrtM) := by
  have hSig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hSig
  have hBsqrtN : B * sqrtN ≠ 0 := mul_ne_zero hB hSqrtN
  have hBsqrtM : B * sqrtM ≠ 0 := mul_ne_zero hB hSqrtM
  have hBsig2 : B * sig_pi ^ 2 ≠ 0 := mul_ne_zero hB hSig2
  have hBsqrtMsig2 : B * sqrtM * sig_pi ^ 2 ≠ 0 := by
    exact mul_ne_zero hBsqrtM hSig2
  have hAll : B * sqrtN * sqrtM * sig_pi ^ 2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hBsqrtN hSqrtM) hSig2
  field_simp [hB, hSig, hSqrtN, hSqrtM, hSig2, hBsqrtN, hBsqrtM, hBsig2, hBsqrtMsig2, hAll]
  ring

end V0020Cert
