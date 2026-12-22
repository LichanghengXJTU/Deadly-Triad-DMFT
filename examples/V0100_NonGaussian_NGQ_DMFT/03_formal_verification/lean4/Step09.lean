import DMFTFoundations

noncomputable section

namespace V0100Cert

open DMFTFoundations

def step09_rho (eps L : ℝ) : ℝ :=
  L / ((1 - eps) * L + eps)

def step09_prod : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | n + 1, f => step09_prod n f * f n

private theorem step09_prod_nonneg (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ step09_prod n f := by
  revert hf
  induction n with
  | zero =>
      intro hf
      simp [step09_prod]
  | succ n ih =>
      intro hf
      have hprev : 0 ≤ step09_prod n f :=
        ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      have hlast : 0 ≤ f n := hf n (Nat.lt_succ_self n)
      exact mul_nonneg hprev hlast

private theorem step09_prod_sq_le (n : ℕ) (rho : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hrho : ∀ b, b < n → 0 < rho b ∧ rho b ≤ C) :
    step09_prod n (fun b => rho b ^ 2) ≤ C ^ (2 * n) := by
  revert hrho
  induction n with
  | zero =>
      intro hrho
      simp [step09_prod]
  | succ n ih =>
      intro hrho
      have ihle : step09_prod n (fun b => rho b ^ 2) ≤ C ^ (2 * n) :=
        ih (fun b hb => hrho b (Nat.lt_succ_of_lt hb))
      have hprev_nonneg : 0 ≤ step09_prod n (fun b => rho b ^ 2) :=
        step09_prod_nonneg n (fun b => rho b ^ 2) (fun b _ => sq_nonneg (rho b))
      have hlast := hrho n (Nat.lt_succ_self n)
      have hlast_nonneg : 0 ≤ rho n ^ 2 := sq_nonneg (rho n)
      have hlast_le : rho n ^ 2 ≤ C ^ 2 := by
        have h0 : 0 ≤ rho n := le_of_lt hlast.1
        have hle : rho n ≤ C := hlast.2
        have hmul := mul_le_mul hle hle h0 hC
        simpa [sq] using hmul
      have hbase : 0 ≤ C ^ (2 * n) := pow_nonneg hC (2 * n)
      have hmul := mul_le_mul ihle hlast_le hlast_nonneg hbase
      calc
        step09_prod (n + 1) (fun b => rho b ^ 2)
            = step09_prod n (fun b => rho b ^ 2) * rho n ^ 2 := rfl
        _ ≤ C ^ (2 * n) * C ^ 2 := hmul
        _ = C ^ (2 * n + 2) := by rw [pow_add]
        _ = C ^ (2 * (n + 1)) := by
              have hExp : 2 * n + 2 = 2 * (n + 1) := by ring
              rw [hExp]

theorem v0100_ngq_step09_compact_measure_pole_elimination
    (N B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (L Q rho_batch : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hepsq : eps = 1 / 4)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hL : ∀ i, i < N → 0 < L i)
    (hQsum : sumN N Q = 1)
    (hW : sumN N (fun i => Q i * step09_rho eps (L i)) ≤ 1 / (1 - eps))
    (hrhob : ∀ b, b < B → 0 < rho_batch b ∧ rho_batch b ≤ 1 / (1 - eps)) :
    (∀ i, i < N →
        0 < step09_rho eps (L i) ∧
        step09_rho eps (L i) ≤ 1 / (1 - eps) ∧
        (1 / (1 - eps) - step09_rho eps (L i)) =
          eps / ((1 - eps) * ((1 - eps) * L i + eps)) ∧
        step09_rho eps (L i) ^ 2 ≤
          step09_rho eps (L i) / (1 - eps) ∧
        0 < (1 - eps) * L i + eps) ∧
    ((1 : ℝ) / (1 - eps) = 4 / 3) ∧
    (sumN N (fun i => Q i * (1 / (1 - eps))) = 1 / (1 - eps)) ∧
    (sumN N (fun i => Q i * step09_rho eps (L i)) ≤ 4 / 3) ∧
    (step09_prod B (fun b => rho_batch b ^ 2) ≤ ((4 : ℝ) / 3) ^ (2 * B)) := by
  subst eps
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a (by norm_num) (by norm_num) hspi hsmu0
  dsimp only at h43
  rcases h43 with ⟨_, _, hcanon, _⟩
  have hUeq : (1 : ℝ) / (1 - (1 / 4 : ℝ)) = ((4 : ℝ) / 3) := hcanon
  have hWeightedUpper :
      sumN N (fun i => Q i * (1 / (1 - (1 / 4 : ℝ)))) =
        1 / (1 - (1 / 4 : ℝ)) := by
    calc
      sumN N (fun i => Q i * (1 / (1 - (1 / 4 : ℝ)))) =
          sumN N Q * (1 / (1 - (1 / 4 : ℝ))) := by
            exact sumN_scale_r N (1 / (1 - (1 / 4 : ℝ))) Q
      _ = 1 * (1 / (1 - (1 / 4 : ℝ))) := by rw [hQsum]
      _ = 1 / (1 - (1 / 4 : ℝ)) := by ring
  have hWeighted43 :
      sumN N (fun i => Q i * step09_rho (1 / 4) (L i)) ≤ ((4 : ℝ) / 3) := by
    have htmp := hW
    rw [hUeq] at htmp
    exact htmp
  have hBatch :
      step09_prod B (fun b => rho_batch b ^ 2) ≤ ((4 : ℝ) / 3) ^ (2 * B) := by
    apply step09_prod_sq_le B rho_batch ((4 : ℝ) / 3)
    · norm_num
    · intro b hb
      have hbnd := hrhob b hb
      constructor
      · exact hbnd.1
      · have htmp := hbnd.2
        rw [hUeq] at htmp
        exact htmp
  refine ⟨?_, hUeq, hWeightedUpper, hWeighted43, hBatch⟩
  intro i hi
  have hLi : 0 < L i := hL i hi
  have h1pos : (0 : ℝ) < 1 - (1 / 4 : ℝ) := by norm_num
  have hprodpos : (0 : ℝ) < (1 - (1 / 4 : ℝ)) * L i := mul_pos h1pos hLi
  have hDpos : (0 : ℝ) < (1 - (1 / 4 : ℝ)) * L i + (1 / 4 : ℝ) := by
    have hqpos : (0 : ℝ) < (1 / 4 : ℝ) := by norm_num
    linarith
  have hRpos : 0 < step09_rho (1 / 4) (L i) := by
    unfold step09_rho
    exact div_pos hLi hDpos
  have hgap :
      (1 : ℝ) / (1 - (1 / 4 : ℝ)) - step09_rho (1 / 4) (L i) =
        (1 / 4 : ℝ) /
          ((1 - (1 / 4 : ℝ)) *
            ((1 - (1 / 4 : ℝ)) * L i + (1 / 4 : ℝ))) := by
    unfold step09_rho
    have h1ne : (1 : ℝ) - (1 / 4 : ℝ) ≠ 0 := by norm_num
    have hDne : (1 - (1 / 4 : ℝ)) * L i + (1 / 4 : ℝ) ≠ 0 := ne_of_gt hDpos
    field_simp [h1ne, hDne]
    ring
  have hgap_pos :
      0 < (1 / 4 : ℝ) /
        ((1 - (1 / 4 : ℝ)) *
          ((1 - (1 / 4 : ℝ)) * L i + (1 / 4 : ℝ))) := by
    apply div_pos
    · norm_num
    · exact mul_pos h1pos hDpos
  have hRle :
      step09_rho (1 / 4) (L i) ≤ 1 / (1 - (1 / 4 : ℝ)) := by
    have hdiff :
        0 < (1 : ℝ) / (1 - (1 / 4 : ℝ)) -
          step09_rho (1 / 4) (L i) := by
      rw [hgap]
      exact hgap_pos
    linarith
  have hsqle :
      step09_rho (1 / 4) (L i) ^ 2 ≤
        step09_rho (1 / 4) (L i) / (1 - (1 / 4 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hRle (le_of_lt hRpos)
    calc
      step09_rho (1 / 4) (L i) ^ 2 =
          step09_rho (1 / 4) (L i) * step09_rho (1 / 4) (L i) := by ring
      _ ≤ step09_rho (1 / 4) (L i) * (1 / (1 - (1 / 4 : ℝ))) := hmul
      _ = step09_rho (1 / 4) (L i) / (1 - (1 / 4 : ℝ)) := by ring
  exact ⟨hRpos, hRle, hgap, hsqle, hDpos⟩

end V0100Cert
