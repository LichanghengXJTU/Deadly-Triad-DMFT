import DMFTFoundations

noncomputable section
namespace V0264Cert
open DMFTFoundations

-- Sampling T, critic learned, actor learned. Finite algebra under the stated closure.
theorem v0264_step08_dual_hst_and_langevin_grouping :
    (∀ (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0),
      let detH := Hdd * Htt - Hdt ^ 2
    let aD   := ( Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (-(1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                 - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
     - (1 / 2) * (uD * aD + utau * atau) =
     -(1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
     yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
     -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (∀ (N M D4 : ℕ) (Xn Xnext Xhat Drift xi_step : Param4),
      dot4 N M D4 Xhat
      { p4_w   := fun j => Xnext.p4_w j - Xn.p4_w j
        p4_pi  := fun j => Xnext.p4_pi j - Xn.p4_pi j
        p4_mu  := fun j => Xnext.p4_mu j - Xn.p4_mu j
        p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
    - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
    dot4 N M D4 Xhat
      { p4_w   := fun j => Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j)
        p4_pi  := fun j => Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j)
        p4_mu  := fun j => Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j)
        p4_aux := fun j => Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) }) ∧
    (∀ (piField muField piMean muMean : ℝ),
      ((muField - piField) - (muMean - piMean)) ^ 2 =
      (piField - piMean) ^ 2 + (muField - muMean) ^ 2 -
      2 * (piField - piMean) * (muField - muMean)) ∧
    (∀ (sampleReward gamma vNext v vNextMean vMean gap gapMean : ℝ),
      ((sampleReward + gamma * vNext - v) - (sampleReward + gamma * vNextMean - vMean)) * (gap - gapMean) =
      gamma * (vNext - vNextMean) * (gap - gapMean) - (v - vMean) * (gap - gapMean)) ∧
    (∀ (B : ℕ) (g h mG mH : Vec) (invB : ℝ),
      (invB * sumN B (fun b => g b - mG b)) * (invB * sumN B (fun c => h c - mH c)) =
      invB ^ 2 * sumN B (fun b => sumN B (fun c => (g b - mG b) * (h c - mH c)))) ∧
    (∀ (pi mu etaPi lam Gpi : ℝ),
      (pi + etaPi * lam * (mu - pi)) + Gpi = (1 - etaPi * lam) * pi + etaPi * lam * mu + Gpi) ∧
    (∀ (pi mu etaMu : ℝ), mu + etaMu * (pi - mu) = etaMu * pi + (1 - etaMu) * mu) := by
  exact ⟨eq17_traj_2d_fourier_hst_completion_of_squares,
    eq42_post_hst_4sec_phase_grouping,
    by intros; ring,
    by intros; ring,
    by intros; rw [← sumN_mul_prod]; ring,
    by intros; ring,
    by intros; ring⟩
end V0264Cert
