import DMFTFoundations

noncomputable section

namespace V0125Cert

open DMFTFoundations

theorem v0125_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ)
    (m_pi m_mu0 sig_pi sig_mu0 gamma : ℝ)
    (a : ℕ → ℝ)
    (w : ℕ → ℝ)
    (hspi : 0 < sig_pi)
    (hsmu0 : 0 < sig_mu0)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ w q)
    (hw_sum : sumN Q w = 1)
    (hmean : sumN Q (fun q => w q * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) = 1) :
    gamma ^ 2 * sumN Q (fun q => w q * (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2)
      ≤ gamma ^ 2 * (4 / 3 : ℝ) := by
  have sum_le_sum : ∀ (n : ℕ) (f g : ℕ → ℝ),
      (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n f g hfg
    induction n with
    | zero =>
        simp [sumN]
    | succ n ih =>
        have hprev : sumN n f ≤ sumN n g :=
          ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
        have hlast : f n ≤ g n := hfg n (Nat.lt_succ_self n)
        have hsucc_f : sumN (Nat.succ n) f = sumN n f + f n := by
          simp [sumN]
        have hsucc_g : sumN (Nat.succ n) g = sumN n g + g n := by
          simp [sumN]
        rw [hsucc_f, hsucc_g]
        linarith

  have h43 : ∀ q, q < Q →
      0 < rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) ∧
      rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) ≤ 4 / 3 := by
    intro q hq
    have hq43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)
      (by norm_num) (by norm_num) hspi hsmu0
    rcases hq43 with ⟨hrat, hbound, h43canon, hprod⟩
    rcases hbound with ⟨hpos, hle⟩
    have hle' : rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) ≤ 4 / 3 := by
      calc
        rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) ≤ 1 / (1 - 1 / 4 : ℝ) := hle
        _ = 4 / 3 := by norm_num
    exact ⟨hpos, hle'⟩

  have hsquare_pt : ∀ q, q < Q →
      w q * (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2 ≤
        w q * ((4 / 3 : ℝ) * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) := by
    intro q hq
    have hp := h43 q hq
    have hrho_nonneg : 0 ≤ rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) :=
      le_of_lt hp.1
    have hrho_le : rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) ≤ 4 / 3 :=
      hp.2
    have hsq : (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2 ≤
        (4 / 3 : ℝ) * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) := by
      have hm := mul_le_mul_of_nonneg_right hrho_le hrho_nonneg
      calc
        (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2
            = rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) *
                rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) := by ring
        _ ≤ (4 / 3 : ℝ) * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q) := hm
    exact mul_le_mul_of_nonneg_left hsq (hw_nonneg q hq)

  have hsquare_sum_le :
      sumN Q (fun q => w q * (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2) ≤
        sumN Q (fun q => w q * ((4 / 3 : ℝ) * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q))) := by
    exact sum_le_sum Q
      (fun q => w q * (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2)
      (fun q => w q * ((4 / 3 : ℝ) * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)))
      hsquare_pt

  have hscale :
      sumN Q (fun q => w q * ((4 / 3 : ℝ) * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q))) =
        (4 / 3 : ℝ) * sumN Q (fun q => w q * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) := by
    calc
      sumN Q (fun q => w q * ((4 / 3 : ℝ) * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)))
          = sumN Q (fun q => (4 / 3 : ℝ) * (w q * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q))) := by
              apply sumN_ext
              intro q hq
              ring
      _ = (4 / 3 : ℝ) * sumN Q (fun q => w q * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) :=
              sumN_scale_l Q (4 / 3 : ℝ) (fun q => w q * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q))

  have hsquare_sum_scaled :
      sumN Q (fun q => w q * (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2) ≤
        (4 / 3 : ℝ) * sumN Q (fun q => w q * rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) := by
    rw [hscale] at hsquare_sum_le
    exact hsquare_sum_le

  have hsq_norm :
      sumN Q (fun q => w q * (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2) ≤
        4 / 3 := by
    rw [hmean] at hsquare_sum_scaled
    simpa using hsquare_sum_scaled

  have hgamma :
      gamma ^ 2 * sumN Q (fun q => w q * (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a q)) ^ 2) ≤
        gamma ^ 2 * (4 / 3 : ℝ) := by
    exact mul_le_mul_of_nonneg_left hsq_norm (sq_nonneg gamma)

  exact hgamma

end V0125Cert

end
