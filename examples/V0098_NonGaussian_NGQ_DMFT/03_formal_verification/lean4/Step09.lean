import DMFTFoundations

noncomputable section

namespace V0098Cert

open DMFTFoundations

theorem v0098_ngq_step09_compact_measure_pole_elimination
    (N B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (a Q : Vec)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hQ : ∀ i, i < N → 0 ≤ Q i) :
    (∀ i : ℕ,
      0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i) ∧
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i) ≤ 1 / (1 - eps))
    ∧ ((1 : ℝ) / (1 - 1 / 4) = 4 / 3)
    ∧ (sumN N (fun i => Q i * (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)) ^ 2)
        ≤ (1 / (1 - eps)) ^ 2 * sumN N (fun i => Q i))
    ∧ (Finset.prod (Finset.range B)
          (fun b => (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a b)) ^ 2)
        ≤ (1 / (1 - eps)) ^ (2 * B)) := by
  let c : ℝ := 1 / (1 - eps)
  let rho : ℕ → ℝ := fun i => rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)
  have hden : 0 < 1 - eps := by linarith
  have hcpos : 0 < c := by
    dsimp [c]
    exact div_pos zero_lt_one hden
  have hrho_bounds : ∀ i : ℕ, 0 < rho i ∧ rho i ≤ c := by
    intro i
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a i) heps0 heps1 hspi hsmu0
    simpa [rho, c] using h43.2.1
  have hrho_sq_le : ∀ i : ℕ, rho i ^ 2 ≤ c ^ 2 := by
    intro i
    have hb := hrho_bounds i
    have hri : 0 ≤ rho i := le_of_lt hb.1
    have hci : 0 ≤ c := le_of_lt hcpos
    have hdiff_nonneg : 0 ≤ (c - rho i) * (c + rho i) := by
      exact mul_nonneg (sub_nonneg.mpr hb.2) (add_nonneg hci hri)
    have hdiff_expand : (c - rho i) * (c + rho i) = c ^ 2 - rho i ^ 2 := by ring
    have hle : 0 ≤ c ^ 2 - rho i ^ 2 := by
      rw [← hdiff_expand]
      exact hdiff_nonneg
    linarith
  have hsumN_mono : ∀ (n : ℕ) (f g : ℕ → ℝ),
      (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n f g hle
    induction n with
    | zero =>
        simp [sumN]
    | succ k ih =>
        have hle_lt : ∀ i, i < k → f i ≤ g i := by
          intro i hi
          exact hle i (Nat.lt_trans hi (Nat.lt_succ_self k))
        have hle_k := hle k (Nat.lt_succ_self k)
        have hsum_le_k := ih hle_lt
        simp [sumN]
        exact add_le_add hsum_le_k hle_k
  have hweighted : sumN N (fun i => Q i * rho i ^ 2) ≤ c ^ 2 * sumN N (fun i => Q i) := by
    have hterm : ∀ i, i < N → Q i * rho i ^ 2 ≤ c ^ 2 * Q i := by
      intro i hi
      have hsq := hrho_sq_le i
      have hqi := hQ i hi
      have hmul : rho i ^ 2 * Q i ≤ c ^ 2 * Q i :=
        mul_le_mul_of_nonneg_right hsq hqi
      calc
        Q i * rho i ^ 2 = rho i ^ 2 * Q i := by ring
        _ ≤ c ^ 2 * Q i := hmul
    have hsum_le := hsumN_mono N (fun i => Q i * rho i ^ 2) (fun i => c ^ 2 * Q i) hterm
    have hscale : sumN N (fun i => c ^ 2 * Q i) = c ^ 2 * sumN N (fun i => Q i) := by
      exact sumN_scale_l N (c ^ 2) (fun i => Q i)
    calc
      sumN N (fun i => Q i * rho i ^ 2) ≤ sumN N (fun i => c ^ 2 * Q i) := hsum_le
      _ = c ^ 2 * sumN N (fun i => Q i) := hscale
  have hprod_pow : ∀ n : ℕ,
      Finset.prod (Finset.range n) (fun b => rho b ^ 2) ≤ (c ^ 2) ^ n := by
    intro n
    induction n with
    | zero =>
        simp
    | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        have hterm_prod : rho k ^ 2 ≤ c ^ 2 := hrho_sq_le k
        have hprod_nonneg : 0 ≤ Finset.prod (Finset.range k) (fun b => rho b ^ 2) := by
          exact Finset.prod_nonneg (fun b hb => sq_nonneg (rho b))
        have hle1 : Finset.prod (Finset.range k) (fun b => rho b ^ 2) * rho k ^ 2 ≤
                    Finset.prod (Finset.range k) (fun b => rho b ^ 2) * c ^ 2 := by
          exact mul_le_mul_of_nonneg_left hterm_prod hprod_nonneg
        have hle2 : Finset.prod (Finset.range k) (fun b => rho b ^ 2) * c ^ 2 ≤
                    (c ^ 2) ^ k * c ^ 2 := by
          exact mul_le_mul_of_nonneg_right ih (sq_nonneg c)
        exact le_trans hle1 hle2
  have hpow_mul : (c ^ 2) ^ B = c ^ (2 * B) := by
    exact (pow_mul c 2 B).symm
  have hproduct : Finset.prod (Finset.range B) (fun b => rho b ^ 2) ≤ c ^ (2 * B) := by
    calc
      Finset.prod (Finset.range B) (fun b => rho b ^ 2) ≤ (c ^ 2) ^ B := hprod_pow B
      _ = c ^ (2 * B) := hpow_mul
  have hcanon : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a 0) heps0 heps1 hspi hsmu0
    exact h43.2.2.1
  constructor
  · intro i
    simpa [rho, c] using hrho_bounds i
  constructor
  · exact hcanon
  constructor
  · simpa [rho, c] using hweighted
  · simpa [rho, c] using hproduct

end V0098Cert
