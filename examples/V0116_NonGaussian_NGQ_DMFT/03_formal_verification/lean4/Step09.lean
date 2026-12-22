import DMFTFoundations

noncomputable section

namespace V0116Cert

open DMFTFoundations

theorem v0116_ngq_step09_compact_measure_pole_elimination
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (Q : ℕ) (w rho : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hw_norm : sumN Q w = 1)
    (hrho : ∀ b, b < Q →
      rho b = rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) :
    let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
    let pi_val := gauss_pdf m_pi sig_pi a
    let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
    let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
    (rho_val = rho_mix_rational eps L_ratio) ∧
    (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
    ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
    (mu_val * rho_val = pi_val ∧
      mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val) ∧
    (sumN Q (fun b => w b * rho b) = rho_val) ∧
    (0 < sumN Q (fun b => w b * rho b) ∧
      sumN Q (fun b => w b * rho b) ≤ 1 / (1 - eps)) := by
  dsimp only
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  dsimp only at h43
  rcases h43 with ⟨hrhoeq, hrest⟩
  rcases hrest with ⟨⟨hpos, hle⟩, hrest2⟩
  rcases hrest2 with ⟨hfour, hrest3⟩
  rcases hrest3 with ⟨hmu, hmu2⟩
  have hsum_ext :
      sumN Q (fun b => w b * rho b) =
        sumN Q (fun b => w b * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) := by
    apply sumN_ext
    intro b hb
    rw [hrho b hb]
  have hsum_norm :
      sumN Q (fun b => w b * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) =
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a := by
    calc
      sumN Q (fun b => w b * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a)
          = sumN Q w * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a := by
              exact sumN_scale_r Q
                (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) w
      _ = 1 * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a := by
              rw [hw_norm]
      _ = rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a := by
              ring
  have hsum :
      sumN Q (fun b => w b * rho b) =
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a := by
    rw [hsum_ext, hsum_norm]
  have hsum_pos :
      0 < sumN Q (fun b => w b * rho b) := by
    rw [hsum]
    exact hpos
  have hsum_le :
      sumN Q (fun b => w b * rho b) ≤ 1 / (1 - eps) := by
    rw [hsum]
    exact hle
  refine ⟨hrhoeq, ⟨⟨hpos, hle⟩, ⟨hfour, ⟨⟨hmu, hmu2⟩, ⟨hsum, ⟨hsum_pos, hsum_le⟩⟩⟩⟩⟩⟩

end V0116Cert
