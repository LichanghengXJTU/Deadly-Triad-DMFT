import DMFTFoundations

noncomputable section

namespace V0123Cert

open DMFTFoundations

def step09_rho (eps L : ℝ) : ℝ :=
  L / ((1 - eps) * L + eps)

def step09_rho_density (m_pi m_mu0 sig_pi sig_mu0 : ℝ) (a : ℕ → ℝ) (b : ℕ) : ℝ :=
  rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a b)

def step09_mu_density (m_pi m_mu0 sig_pi sig_mu0 : ℝ) (a : ℕ → ℝ) (b : ℕ) : ℝ :=
  mu_mix_pdf (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a b)

def step09_pi_density (m_pi sig_pi : ℝ) (a : ℕ → ℝ) (b : ℕ) : ℝ :=
  gauss_pdf m_pi sig_pi (a b)

def step09_sqprod (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => step09_sqprod r n * (r n) ^ 2

theorem v0123_ngq_step09_compact_measure_pole_elimination
    (N M B : ℕ) (P : Param3)
    (m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (a : ℕ → ℝ) (Q : ℕ → ℝ)
    (hQ : ∀ b, b < B → 0 ≤ Q b) :
    ((1 : ℝ) / (1 - (1 / 4 : ℝ)) = 4 / 3) ∧
    (∀ L : ℝ, 0 < L →
      0 < step09_rho (1 / 4) L ∧
      step09_rho (1 / 4) L ≤ 4 / 3 ∧
      ((1 : ℝ) / (1 - (1 / 4 : ℝ)) - step09_rho (1 / 4) L =
        (1 / 4 : ℝ) /
          ((1 - (1 / 4 : ℝ)) * ((1 - (1 / 4 : ℝ)) * L + (1 / 4 : ℝ))))) ∧
    (∀ b, b < B →
      0 < step09_rho_density m_pi m_mu0 sig_pi sig_mu0 a b ∧
      step09_rho_density m_pi m_mu0 sig_pi sig_mu0 a b ≤ 4 / 3 ∧
      step09_mu_density m_pi m_mu0 sig_pi sig_mu0 a b *
          step09_rho_density m_pi m_mu0 sig_pi sig_mu0 a b =
        step09_pi_density m_pi sig_pi a b ∧
      step09_mu_density m_pi m_mu0 sig_pi sig_mu0 a b *
          (step09_rho_density m_pi m_mu0 sig_pi sig_mu0 a b) ^ 2 ≤
        (4 / 3 : ℝ) * step09_pi_density m_pi sig_pi a b) ∧
    step09_sqprod (step09_rho_density m_pi m_mu0 sig_pi sig_mu0 a) B ≤
      (4 / 3 : ℝ) ^ (2 * B) ∧
    sumN B
        (fun b => Q b * (step09_rho_density m_pi m_mu0 sig_pi sig_mu0 a b) ^ 2) ≤
      ((4 / 3 : ℝ) ^ 2) * sumN B Q := by
  let rho : ℕ → ℝ := step09_rho_density m_pi m_mu0 sig_pi sig_mu0 a
  let muD : ℕ → ℝ := step09_mu_density m_pi m_mu0 sig_pi sig_mu0 a
  let piD : ℕ → ℝ := step09_pi_density m_pi sig_pi a

  have h43base := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a 0)
    (by norm_num) (by norm_num) hspi hsmu0
  dsimp only at h43base
  rcases h43base with ⟨_, _, hCanon, _⟩

  have hRat : ∀ L : ℝ, 0 < L →
      0 < step09_rho (1 / 4) L ∧
      step09_rho (1 / 4) L ≤ 4 / 3 ∧
      ((1 : ℝ) / (1 - (1 / 4 : ℝ)) - step09_rho (1 / 4) L =
        (1 / 4 : ℝ) /
          ((1 - (1 / 4 : ℝ)) * ((1 - (1 / 4 : ℝ)) * L + (1 / 4 : ℝ)))) := by
    intro L hL
    have hden : 0 < (1 - (1 / 4 : ℝ)) * L + (1 / 4 : ℝ) := by
      norm_num
      linarith
    have hpos : 0 < step09_rho (1 / 4) L := by
      unfold step09_rho
      exact div_pos hL hden
    have hle : step09_rho (1 / 4) L ≤ 4 / 3 := by
      unfold step09_rho
      rw [div_le_iff₀ hden]
      norm_num
      linarith
    have hdiff : (1 : ℝ) / (1 - (1 / 4 : ℝ)) - step09_rho (1 / 4) L =
        (1 / 4 : ℝ) /
          ((1 - (1 / 4 : ℝ)) * ((1 - (1 / 4 : ℝ)) * L + (1 / 4 : ℝ))) := by
      unfold step09_rho
      have hc : (1 - (1 / 4 : ℝ)) ≠ 0 := by norm_num
      field_simp [ne_of_gt hden, hc] <;> ring
    exact ⟨hpos, hle, hdiff⟩

  have hDens : ∀ b, b < B →
      0 < rho b ∧ rho b ≤ 4 / 3 ∧ muD b * rho b = piD b ∧
      muD b * (rho b) ^ 2 ≤ (4 / 3 : ℝ) * piD b := by
    intro b hb
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a b)
      (by norm_num) (by norm_num) hspi hsmu0
    dsimp only at h43
    rcases h43 with ⟨_, hBounds, _, hDen⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hBounds.1
    · have hub := hBounds.2
      rw [hCanon] at hub
      exact hub
    · exact hDen.1
    · have hsqden := hDen.2
      rw [hCanon] at hsqden
      exact hsqden

  have hSq : ∀ b, b < B → (rho b) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
    intro b hb
    have hd := hDens b hb
    have hpos := hd.1
    have hle := hd.2.1
    calc
      (rho b) ^ 2 = rho b * rho b := by ring
      _ ≤ (4 / 3 : ℝ) * rho b := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
      _ ≤ (4 / 3 : ℝ) * (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = (4 / 3 : ℝ) ^ 2 := by ring

  have hProdPow : ∀ n, n ≤ B → step09_sqprod rho n ≤ ((4 / 3 : ℝ) ^ 2) ^ n := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [step09_sqprod]
    | succ n ih =>
        intro hn
        have hnB : n < B := Nat.lt_of_succ_le hn
        have hsqn := hSq n hnB
        have hprev := ih (Nat.le_of_succ_le hn)
        calc
          step09_sqprod rho (n + 1) = step09_sqprod rho n * (rho n) ^ 2 := rfl
          _ ≤ ((4 / 3 : ℝ) ^ 2) ^ n * (4 / 3 : ℝ) ^ 2 := by
              exact mul_le_mul hprev hsqn (sq_nonneg (rho n))
                (pow_nonneg (by norm_num : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ 2) n)
          _ = ((4 / 3 : ℝ) ^ 2) ^ (n + 1) := by
              exact (pow_succ ((4 / 3 : ℝ) ^ 2) n).symm

  have hProd : step09_sqprod rho B ≤ (4 / 3 : ℝ) ^ (2 * B) := by
    have hp := hProdPow B (le_refl B)
    simpa [pow_mul] using hp

  have hWeightPow : ∀ n, n ≤ B →
      sumN n (fun b => Q b * (rho b) ^ 2) ≤
        (4 / 3 : ℝ) ^ 2 * sumN n Q := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [sumN]
    | succ n ih =>
        intro hn
        have hnB : n < B := Nat.lt_of_succ_le hn
        have hQn : 0 ≤ Q n := hQ n hnB
        have hsqn := hSq n hnB
        have hterm : Q n * (rho n) ^ 2 ≤ Q n * (4 / 3 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsqn hQn
        have hprev := ih (Nat.le_of_succ_le hn)
        have hrecL : sumN (n + 1) (fun b => Q b * (rho b) ^ 2) =
            sumN n (fun b => Q b * (rho b) ^ 2) + Q n * (rho n) ^ 2 := by
          simp only [sumN] <;> ac_rfl
        have hrecQ : sumN (n + 1) Q = sumN n Q + Q n := by
          simp only [sumN] <;> ac_rfl
        rw [hrecL, hrecQ]
        nlinarith [hprev, hterm]

  have hWeighted :
      sumN B (fun b => Q b * (rho b) ^ 2) ≤
        (4 / 3 : ℝ) ^ 2 * sumN B Q :=
    hWeightPow B (le_refl B)

  exact ⟨hCanon, hRat, hDens, hProd, hWeighted⟩

end V0123Cert
