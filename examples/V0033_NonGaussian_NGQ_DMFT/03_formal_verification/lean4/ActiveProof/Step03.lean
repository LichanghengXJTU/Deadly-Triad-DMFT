import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

private def step03_coeffW (etaW Bbatch sqrtN : ℝ) : ℝ :=
  -etaW / (Bbatch * sqrtN)

private def step03_coeffPi (etaPi Bbatch sqrtM sigpi : ℝ) : ℝ :=
  -etaPi / (Bbatch * sqrtM) / sigpi ^ 2

private def step03_invSqrt (x : ℝ) : ℝ :=
  1 / x

private def step03_sourceKin (Jw Jpi Jmu wNow thetaPiNow thetaMuNow : ℝ) : ℝ :=
  Jw * wNow + Jpi * thetaPiNow + Jmu * thetaMuNow

private def step03_parKin
    (wHat thetaPiHat thetaMuHat wNow wNext thetaPiNow thetaPiNext thetaMuNow thetaMuNext : ℝ) : ℝ :=
  wHat * (wNext - wNow) +
    thetaPiHat * (thetaPiNext - thetaPiNow) +
    thetaMuHat * (thetaMuNext - thetaMuNow)

private def step03_wCons
    (etaW Bbatch sqrtN wHat Ftr rho Delta phiS : ℝ) : ℝ :=
  step03_coeffW etaW Bbatch sqrtN * wHat * Ftr * rho * Delta * phiS

private def step03_piCons
    (etaPi Bbatch sqrtM thetaPiHat kzero rho Delta Ract sigpi psiS : ℝ) : ℝ :=
  step03_coeffPi etaPi Bbatch sqrtM sigpi * thetaPiHat * kzero * rho * Delta * Ract * psiS

private def step03_Fcons (Fhat Fnext inext gamma rho Ftr : ℝ) : ℝ :=
  Fhat * (Fnext - inext - gamma * rho * Ftr)

private def step03_DeltaCons
    (DeltaHat Delta rew gamma wNow phiNext sqrtN phiS : ℝ) : ℝ :=
  DeltaHat * (Delta - rew - gamma * wNow * phiNext * step03_invSqrt sqrtN
    + wNow * phiS * step03_invSqrt sqrtN)

private def step03_tauCons (tauHat tauNow mPi mMu : ℝ) : ℝ :=
  tauHat * (tauNow - mPi + mMu)

private def step03_Jphi
    (etaW Bbatch sqrtN wHat Ftr rho Delta DeltaHat wNow : ℝ) : ℝ :=
  step03_coeffW etaW Bbatch sqrtN * wHat * Ftr * rho * Delta
    + DeltaHat * wNow * step03_invSqrt sqrtN

private def step03_JphiNext (gamma DeltaHat wNow sqrtN : ℝ) : ℝ :=
  -gamma * DeltaHat * wNow * step03_invSqrt sqrtN

private def step03_Jpsi
    (etaPi Bbatch sqrtM thetaPiHat kzero rho Delta Ract sigpi : ℝ) : ℝ :=
  step03_coeffPi etaPi Bbatch sqrtM sigpi * thetaPiHat * kzero * rho * Delta * Ract

private def step03_Sfeat (Jphi JphiNext Jpsi phiS phiNext psiS : ℝ) : ℝ :=
  Jphi * phiS + JphiNext * phiNext + Jpsi * psiS

private def step03_FkinExpanded (Fhat Fnext inext gamma rho Ftr : ℝ) : ℝ :=
  Fhat * Fnext - Fhat * inext - Fhat * gamma * rho * Ftr

private def step03_DeltaKinExpanded (DeltaHat Delta rew : ℝ) : ℝ :=
  DeltaHat * Delta - DeltaHat * rew

private def step03_tauKinExpanded (tauHat tauNow mPi mMu : ℝ) : ℝ :=
  tauHat * tauNow - tauHat * mPi + tauHat * mMu

private def step03_Skin
    (sourceKin parKin FkinExpanded DeltaKinExpanded tauKinExpanded : ℝ) : ℝ :=
  sourceKin + parKin + FkinExpanded + DeltaKinExpanded + tauKinExpanded

private def step03_Stot
    (sourceKin parKin wCons piCons Fcons DeltaCons tauCons : ℝ) : ℝ :=
  sourceKin + parKin + wCons + piCons + Fcons + DeltaCons + tauCons

theorem v0033_ngq_step03_fourier_trace_split
    (Jw Jpi Jmu wNow wNext thetaPiNow thetaPiNext thetaMuNow thetaMuNext
      wHat thetaPiHat thetaMuHat
      etaW etaPi Bbatch sqrtN sqrtM sigpi gamma rho Ftr Fnext inext Fhat
      Delta Ract kzero phiS phiNext psiS DeltaHat rew tauNow mPi mMu tauHat : ℝ) :
    step03_Stot
        (step03_sourceKin Jw Jpi Jmu wNow thetaPiNow thetaMuNow)
        (step03_parKin wHat thetaPiHat thetaMuHat wNow wNext thetaPiNow thetaPiNext thetaMuNow thetaMuNext)
        (step03_wCons etaW Bbatch sqrtN wHat Ftr rho Delta phiS)
        (step03_piCons etaPi Bbatch sqrtM thetaPiHat kzero rho Delta Ract sigpi psiS)
        (step03_Fcons Fhat Fnext inext gamma rho Ftr)
        (step03_DeltaCons DeltaHat Delta rew gamma wNow phiNext sqrtN phiS)
        (step03_tauCons tauHat tauNow mPi mMu)
      =
    step03_Skin
        (step03_sourceKin Jw Jpi Jmu wNow thetaPiNow thetaMuNow)
        (step03_parKin wHat thetaPiHat thetaMuHat wNow wNext thetaPiNow thetaPiNext thetaMuNow thetaMuNext)
        (step03_FkinExpanded Fhat Fnext inext gamma rho Ftr)
        (step03_DeltaKinExpanded DeltaHat Delta rew)
        (step03_tauKinExpanded tauHat tauNow mPi mMu)
      +
    step03_Sfeat
        (step03_Jphi etaW Bbatch sqrtN wHat Ftr rho Delta DeltaHat wNow)
        (step03_JphiNext gamma DeltaHat wNow sqrtN)
        (step03_Jpsi etaPi Bbatch sqrtM thetaPiHat kzero rho Delta Ract sigpi)
        phiS phiNext psiS := by
  unfold step03_Stot step03_Skin step03_Sfeat step03_sourceKin step03_parKin
    step03_wCons step03_piCons step03_Fcons step03_DeltaCons step03_tauCons
    step03_Jphi step03_JphiNext step03_Jpsi step03_FkinExpanded
    step03_DeltaKinExpanded step03_tauKinExpanded
  ring

end V0033Cert
