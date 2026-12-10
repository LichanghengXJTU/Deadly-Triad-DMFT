import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step03_fourier_trace_split
    (etaW etaPi Bbatch Ndim Mdim fstar sigpi Ract gamma rho
      Ftr Fnext inext Fhat Deltahat Dcur rr ww wwhat phiCur phiNext
      tauhat taucur bpi bmu thetaPiCur thetaMuCur psiCur thetaPiHat
      thetaMuHat wNext wCur thetaPiNext thetaMuNext : ℝ) :
    let cw : ℝ := etaW * (Bbatch * Real.sqrt Ndim)⁻¹
    let cp : ℝ := etaPi * (Bbatch * Real.sqrt Mdim)⁻¹
    let invSqrtM : ℝ := (Real.sqrt Mdim)⁻¹
    let invSigpi2 : ℝ := (sigpi ^ 2)⁻¹
    let Jphi : ℝ := Deltahat * ww - wwhat * cw * fstar * rho * Dcur
    let JphiNext : ℝ := -gamma * Deltahat * ww
    let Jpsi : ℝ :=
      -tauhat * (thetaPiCur - thetaMuCur) * invSqrtM
        - thetaPiHat * cp * Ftr * rho * Dcur * Ract * invSigpi2
    let StotLHS : ℝ :=
      Fhat * (Fnext - inext - gamma * rho * Ftr)
      + Deltahat * (Dcur - rr - gamma * ww * phiNext + ww * phiCur)
      + tauhat * (taucur - (bpi + thetaPiCur * psiCur * invSqrtM)
          + (bmu + thetaMuCur * psiCur * invSqrtM))
      + wwhat * (wNext - wCur)
      - wwhat * cw * fstar * rho * Dcur * phiCur
      + thetaPiHat * (thetaPiNext - thetaPiCur)
      - thetaPiHat * cp * Ftr * rho * Dcur * Ract * invSigpi2 * psiCur
      + thetaMuHat * (thetaMuNext - thetaMuCur)
    let SkinNGQ : ℝ :=
      Fhat * (Fnext - inext - gamma * rho * Ftr)
      + Deltahat * (Dcur - rr)
      + tauhat * (taucur - bpi + bmu)
      + wwhat * (wNext - wCur)
      + thetaPiHat * (thetaPiNext - thetaPiCur)
      + thetaMuHat * (thetaMuNext - thetaMuCur)
    let SfeatNGQ : ℝ := Jphi * phiCur + JphiNext * phiNext + Jpsi * psiCur
    StotLHS = SkinNGQ + SfeatNGQ := by
  dsimp only
  ring

end V0030Cert
