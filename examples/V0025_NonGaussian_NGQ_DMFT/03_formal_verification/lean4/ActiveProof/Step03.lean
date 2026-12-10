import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step03_fourier_trace_split
    (N M B : ℕ)
    (etaW etaPi gamma rho wcur wnext thpicur thpinext thmucur thmunext
      ThatW ThatThpi ThatThmu Delta ThatDelta r phi phip psi Fhat Fnext Ftr inext
      tau bmu bpi ThatTau kzero Ract sigpi2 : ℝ) :
    (ThatW * (wnext - wcur - etaW * (kzero * rho * Delta) * phi /
        ((B : ℝ) * Real.sqrt (N : ℝ)))
      + ThatThpi * (thpinext - thpicur - etaPi *
          (Ftr * rho * Delta * Ract / sigpi2) * psi /
          ((B : ℝ) * Real.sqrt (M : ℝ)))
      + ThatThmu * (thmunext - thmucur)
      + ThatDelta * (Delta - r - gamma * wcur * phip / Real.sqrt (N : ℝ)
          + wcur * phi / Real.sqrt (N : ℝ))
      + ThatTau * (tau - bmu + bpi + (thpicur - thmucur) * psi /
          Real.sqrt (M : ℝ))
      + Fhat * (Fnext - inext - gamma * rho * Ftr))
    =
    (ThatW * wnext - ThatW * wcur
      + ThatThpi * thpinext - ThatThpi * thpicur
      + ThatThmu * thmunext - ThatThmu * thmucur
      + ThatDelta * Delta - ThatDelta * r
      + ThatTau * tau - ThatTau * bmu + ThatTau * bpi
      + Fhat * Fnext - Fhat * inext - gamma * rho * Ftr * Fhat)
    + ((ThatDelta * wcur / Real.sqrt (N : ℝ)
          - etaW * ThatW * (kzero * rho * Delta) /
            ((B : ℝ) * Real.sqrt (N : ℝ))) * phi
      + (-gamma * ThatDelta * wcur / Real.sqrt (N : ℝ)) * phip
      + ((ThatTau * (thpicur - thmucur) / Real.sqrt (M : ℝ)
          - etaPi * ThatThpi * (Ftr * rho * Delta * Ract / sigpi2) /
            ((B : ℝ) * Real.sqrt (M : ℝ))) * psi)) := by
  ring

end V0025Cert
