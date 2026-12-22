import DMFTFoundations

noncomputable section

namespace V0131Cert

open DMFTFoundations

def step09_pi (m_pi sig_pi a : ℝ) : ℝ :=
  gauss_pdf m_pi sig_pi a

def step09_mu (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) : ℝ :=
  mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a

def step09_rho (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) : ℝ :=
  rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a

theorem v0131_ngq_step09_compact_measure_pole_elimination
    (N B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (Q a : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hQ : ∀ n : ℕ, 0 ≤ Q n) :
    (1 / (1 - (1 / 4 : ℝ)) = 4 / 3) ∧
    ((1 / (1 - (1 / 4 : ℝ))) ^ (2 * B) = (4 / 3) ^ (2 * B)) ∧
    (0 < 1 / (1 - eps)) ∧
    (∀ n : ℕ,
      0 < step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n) ∧
      step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n) ≤ 1 / (1 - eps) ∧
      step09_mu eps m_pi m_mu0 sig_pi sig_mu0 (a n) *
        step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n) =
        step09_pi m_pi sig_pi (a n) ∧
      step09_mu eps m_pi m_mu0 sig_pi sig_mu0 (a n) *
        (step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n)) ^ 2 ≤
        (1 / (1 - eps)) * step09_pi m_pi sig_pi (a n) ∧
      Q n * (step09_mu eps m_pi m_mu0 sig_pi sig_mu0 (a n) *
        (step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n)) ^ 2) ≤
        Q n * ((1 / (1 - eps)) * step09_pi m_pi sig_pi (a n))) ∧
    (sumN N (fun n => Q n * (step09_mu eps m_pi m_mu0 sig_pi sig_mu0 (a n) *
      step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n))) =
      sumN N (fun n => Q n * step09_pi m_pi sig_pi (a n))) := by
  have hbase : (1 / (1 - (1 / 4 : ℝ)) = 4 / 3) := by
    norm_num
  have hpow :
      (1 / (1 - (1 / 4 : ℝ))) ^ (2 * B) = (4 / 3) ^ (2 * B) := by
    rw [hbase]
  have hdenpos : 0 < 1 / (1 - eps) := by
    have hposden : 0 < 1 - eps := by
      linarith
    exact one_div_pos.mpr hposden
  have hpoint :
      ∀ n : ℕ,
        0 < step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n) ∧
        step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n) ≤ 1 / (1 - eps) ∧
        step09_mu eps m_pi m_mu0 sig_pi sig_mu0 (a n) *
          step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n) =
          step09_pi m_pi sig_pi (a n) ∧
        step09_mu eps m_pi m_mu0 sig_pi sig_mu0 (a n) *
          (step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n)) ^ 2 ≤
          (1 / (1 - eps)) * step09_pi m_pi sig_pi (a n) ∧
        Q n * (step09_mu eps m_pi m_mu0 sig_pi sig_mu0 (a n) *
          (step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n)) ^ 2) ≤
          Q n * ((1 / (1 - eps)) * step09_pi m_pi sig_pi (a n)) := by
    intro n
    have h43 :=
      eq43_behavior_B_mixture_importance_ratio_and_tight_bound
        eps m_pi m_mu0 sig_pi sig_mu0 (a n) heps0 heps1 hspi hsmu0
    dsimp only at h43
    rcases h43 with ⟨hρrel, hrest1⟩
    rcases hrest1 with ⟨hposle, hrest2⟩
    rcases hposle with ⟨hpos, hle⟩
    rcases hrest2 with ⟨hcanon, hdmix⟩
    rcases hdmix with ⟨hmuEq, hmuLe⟩
    dsimp [step09_rho, step09_mu, step09_pi]
    refine ⟨hpos, hle, ?_, ?_, ?_⟩
    · exact hmuEq
    · exact hmuLe
    · exact mul_le_mul_of_nonneg_left hmuLe (hQ n)
  have hsum :
      sumN N (fun n => Q n * (step09_mu eps m_pi m_mu0 sig_pi sig_mu0 (a n) *
        step09_rho eps m_pi m_mu0 sig_pi sig_mu0 (a n))) =
        sumN N (fun n => Q n * step09_pi m_pi sig_pi (a n)) := by
    apply sumN_ext
    intro n hn
    have hpn := hpoint n
    rcases hpn with ⟨_, hrest1⟩
    rcases hrest1 with ⟨_, hrest2⟩
    rcases hrest2 with ⟨hmuEq, _⟩
    exact congrArg (fun x : ℝ => Q n * x) hmuEq
  refine ⟨hbase, hpow, hdenpos, hpoint, hsum⟩

end V0131Cert
