import DMFTFoundations

noncomputable section
namespace V0259Cert
open DMFTFoundations

-- Sampling T, critic trace, actor learned. Finite algebra under the stated closure.
theorem v0259_ngq_step08_functional_measure_pushforward :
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
    (∀ (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1),
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (∀ (interestNext gamma rho F : ℝ),
       (interestNext + gamma * rho * F) ^ 2 =
       interestNext ^ 2 + 2 * interestNext * gamma * rho * F + (gamma * rho) ^ 2 * F ^ 2) ∧
    (∀ (iNext iAfter gamma rhoCurrent rhoNext F : ℝ),
       iAfter + gamma * rhoNext * (iNext + gamma * rhoCurrent * F) =
       iAfter + gamma * rhoNext * iNext + gamma ^ 2 * rhoNext * rhoCurrent * F) := by
  exact ⟨eq17_traj_2d_fourier_hst_completion_of_squares,
    eq46_functional_particle_pushforward_conservation,
    by intros; ring,
    by intros; ring⟩
end V0259Cert
