import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

private def step03_Jphi
    (DeltaHat w denN eta_w B What Ftr rho Delta : ℝ) : ℝ :=
  DeltaHat * w / denN - eta_w / (B * denN) * What * Ftr * rho * Delta

private def step03_JphiP (gamma DeltaHat w denN : ℝ) : ℝ :=
  - gamma * DeltaHat * w / denN

private def step03_Jpsi
    (tauHat thetapi thetamu denM eta_pi B ThetapiHat rho Delta Ract sigpi : ℝ) : ℝ :=
  tauHat * (thetapi - thetamu) / denM -
    eta_pi / (B * denM) * ThetapiHat * rho * Delta * Ract / sigpi ^ 2

private def step03_featureExpanded
    (Bbatch denN denM sigpi gamma eta_w eta_pi : ℝ)
    (w thetapi thetamu : ℝ)
    (What ThetapiHat : ℝ)
    (Ftr rho Delta DeltaHat : ℝ)
    (tauHat Ract : ℝ)
    (phiFeat phiPFeat psiFeat : ℝ) : ℝ :=
  - eta_w / (Bbatch * denN) * What * Ftr * rho * Delta * phiFeat
  - eta_pi / (Bbatch * denM) * ThetapiHat * rho * Delta * Ract / sigpi ^ 2 * psiFeat
  + DeltaHat * w * phiFeat / denN
  - gamma * DeltaHat * w * phiPFeat / denN
  + tauHat * (thetapi - thetamu) * psiFeat / denM

private def step03_A
    (w thetapi thetamu : ℕ → ℝ)
    (What ThetapiHat ThetamuHat : ℕ → ℝ) : ℕ → ℝ :=
  fun n =>
    What n * (w (n + 1) - w n) +
    ThetapiHat n * (thetapi (n + 1) - thetapi n) +
    ThetamuHat n * (thetamu (n + 1) - thetamu n)

private def step03_C
    (gamma b_mu b_pi : ℝ)
    (F inext Fhat rho Delta r DeltaHat tau tauHat : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun n b =>
    Fhat n b * (F n (b + 1) - inext n b - gamma * rho n b * F n b) +
    DeltaHat n b * (Delta n b - r n b) +
    tauHat n b * (tau n b - b_mu + b_pi)

private def step03_D
    (Bbatch denN denM sigpi gamma eta_w eta_pi : ℝ)
    (w thetapi thetamu : ℕ → ℝ)
    (What ThetapiHat : ℕ → ℝ)
    (F rho Delta DeltaHat tauHat Ract : ℕ → ℕ → ℝ)
    (phiFeat phiPFeat psiFeat : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun n b =>
    step03_featureExpanded Bbatch denN denM sigpi gamma eta_w eta_pi
      (w n) (thetapi n) (thetamu n) (What n) (ThetapiHat n)
      (F n b) (rho n b) (Delta n b) (DeltaHat n b)
      (tauHat n b) (Ract n b) (phiFeat n b) (phiPFeat n b) (psiFeat n b)

private def step03_J
    (Bbatch denN denM sigpi gamma eta_w eta_pi : ℝ)
    (w thetapi thetamu : ℕ → ℝ)
    (What ThetapiHat : ℕ → ℝ)
    (F rho Delta DeltaHat tauHat Ract : ℕ → ℕ → ℝ)
    (phiFeat phiPFeat psiFeat : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun n b =>
    (step03_Jphi (DeltaHat n b) (w n) denN eta_w Bbatch (What n) (F n b) (rho n b) (Delta n b)) * phiFeat n b +
    (step03_JphiP gamma (DeltaHat n b) (w n) denN) * phiPFeat n b +
    (step03_Jpsi (tauHat n b) (thetapi n) (thetamu n) denM eta_pi Bbatch (ThetapiHat n) (rho n b) (Delta n b) (Ract n b) sigpi) * psiFeat n b

private def step03_Skin
    (N B : ℕ)
    (gamma b_mu b_pi : ℝ)
    (w thetapi thetamu : ℕ → ℝ)
    (What ThetapiHat ThetamuHat : ℕ → ℝ)
    (F inext Fhat rho Delta r DeltaHat tau tauHat : ℕ → ℕ → ℝ) : ℝ :=
  sumN N (fun n =>
    step03_A w thetapi thetamu What ThetapiHat ThetamuHat n +
    sumN B (fun b =>
      step03_C gamma b_mu b_pi F inext Fhat rho Delta r DeltaHat tau tauHat n b))

private def step03_Sfeat
    (N B : ℕ)
    (Bbatch denN denM sigpi gamma eta_w eta_pi : ℝ)
    (w thetapi thetamu : ℕ → ℝ)
    (What ThetapiHat : ℕ → ℝ)
    (F rho Delta DeltaHat tauHat Ract : ℕ → ℕ → ℝ)
    (phiFeat phiPFeat psiFeat : ℕ → ℕ → ℝ) : ℝ :=
  sumN N (fun n =>
    sumN B (fun b =>
      step03_J Bbatch denN denM sigpi gamma eta_w eta_pi
        w thetapi thetamu What ThetapiHat
        F rho Delta DeltaHat tauHat Ract phiFeat phiPFeat psiFeat n b))

private def step03_Stot
    (N B : ℕ)
    (Bbatch denN denM sigpi gamma eta_w eta_pi b_mu b_pi : ℝ)
    (w thetapi thetamu : ℕ → ℝ)
    (What ThetapiHat ThetamuHat : ℕ → ℝ)
    (F inext Fhat rho Delta r DeltaHat tau tauHat Ract : ℕ → ℕ → ℝ)
    (phiFeat phiPFeat psiFeat : ℕ → ℕ → ℝ) : ℝ :=
  sumN N (fun n =>
    step03_A w thetapi thetamu What ThetapiHat ThetamuHat n +
    sumN B (fun b =>
      step03_C gamma b_mu b_pi F inext Fhat rho Delta r DeltaHat tau tauHat n b +
      step03_D Bbatch denN denM sigpi gamma eta_w eta_pi
        w thetapi thetamu What ThetapiHat
        F rho Delta DeltaHat tauHat Ract phiFeat phiPFeat psiFeat n b))

theorem v0032_ngq_step03_fourier_trace_split
    (N B : ℕ)
    (Bbatch denN denM sigpi gamma eta_w eta_pi b_mu b_pi : ℝ)
    (w thetapi thetamu : ℕ → ℝ)
    (What ThetapiHat ThetamuHat : ℕ → ℝ)
    (F inext Fhat rho Delta r DeltaHat tau tauHat Ract : ℕ → ℕ → ℝ)
    (phiFeat phiPFeat psiFeat : ℕ → ℕ → ℝ)
    (hB : Bbatch ≠ 0) (hN : denN ≠ 0) (hM : denM ≠ 0) (hS : sigpi ≠ 0)
    (hBN : Bbatch * denN ≠ 0) (hBM : Bbatch * denM ≠ 0)
    (hNB : denN * Bbatch ≠ 0) (hMB : denM * Bbatch ≠ 0)
    (hS2 : sigpi ^ 2 ≠ 0) (hSsq : sigpi * sigpi ≠ 0) :
    step03_Stot N B Bbatch denN denM sigpi gamma eta_w eta_pi b_mu b_pi
      w thetapi thetamu What ThetapiHat ThetamuHat
      F inext Fhat rho Delta r DeltaHat tau tauHat Ract
      phiFeat phiPFeat psiFeat =
    step03_Skin N B gamma b_mu b_pi
      w thetapi thetamu What ThetapiHat ThetamuHat
      F inext Fhat rho Delta r DeltaHat tau tauHat
    +
    step03_Sfeat N B Bbatch denN denM sigpi gamma eta_w eta_pi
      w thetapi thetamu What ThetapiHat
      F rho Delta DeltaHat tauHat Ract
      phiFeat phiPFeat psiFeat := by
  dsimp only [step03_Stot, step03_Skin, step03_Sfeat]
  let A : ℕ → ℝ := step03_A w thetapi thetamu What ThetapiHat ThetamuHat
  let C : ℕ → ℕ → ℝ :=
    step03_C gamma b_mu b_pi F inext Fhat rho Delta r DeltaHat tau tauHat
  let D : ℕ → ℕ → ℝ :=
    step03_D Bbatch denN denM sigpi gamma eta_w eta_pi
      w thetapi thetamu What ThetapiHat
      F rho Delta DeltaHat tauHat Ract phiFeat phiPFeat psiFeat
  let J : ℕ → ℕ → ℝ :=
    step03_J Bbatch denN denM sigpi gamma eta_w eta_pi
      w thetapi thetamu What ThetapiHat
      F rho Delta DeltaHat tauHat Ract phiFeat phiPFeat psiFeat
  change sumN N (fun n => A n + sumN B (fun b => C n b + D n b)) =
    sumN N (fun n => A n + sumN B (fun b => C n b)) +
      sumN N (fun n => sumN B (fun b => J n b))
  have hD : ∀ n b, D n b = J n b := by
    intro n b
    dsimp only [D, J, step03_D, step03_J, step03_featureExpanded,
      step03_Jphi, step03_JphiP, step03_Jpsi]
    field_simp [hB, hN, hM, hS, hBN, hBM, hNB, hMB, hS2, hSsq] <;> ring
  calc
    sumN N (fun n => A n + sumN B (fun b => C n b + D n b))
        = sumN N (fun n => A n + sumN B (fun b => C n b + J n b)) := by
          apply sumN_ext
          intro n hn
          have h : sumN B (fun b => C n b + D n b) =
              sumN B (fun b => C n b + J n b) := by
            apply sumN_ext
            intro b hb
            exact congrArg (fun x => C n b + x) (hD n b)
          exact congrArg (fun x => A n + x) h
    _ = sumN N (fun n => A n + (sumN B (fun b => C n b) + sumN B (fun b => J n b))) := by
          apply sumN_ext
          intro n hn
          exact congrArg (fun x => A n + x)
            (sumN_plus B (fun b => C n b) (fun b => J n b))
    _ = sumN N (fun n => (A n + sumN B (fun b => C n b)) + sumN B (fun b => J n b)) := by
          apply sumN_ext
          intro n hn
          ring
    _ = sumN N (fun n => A n + sumN B (fun b => C n b)) +
          sumN N (fun n => sumN B (fun b => J n b)) := by
          exact sumN_plus N
            (fun n => A n + sumN B (fun b => C n b))
            (fun n => sumN B (fun b => J n b))
    _ = step03_Skin N B gamma b_mu b_pi
          w thetapi thetamu What ThetapiHat ThetamuHat
          F inext Fhat rho Delta r DeltaHat tau tauHat
        + step03_Sfeat N B Bbatch denN denM sigpi gamma eta_w eta_pi
          w thetapi thetamu What ThetapiHat
          F rho Delta DeltaHat tauHat Ract
          phiFeat phiPFeat psiFeat := rfl

end V0032Cert
