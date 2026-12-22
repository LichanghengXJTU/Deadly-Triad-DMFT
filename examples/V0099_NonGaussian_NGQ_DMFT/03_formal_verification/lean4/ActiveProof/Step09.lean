import DMFTFoundations

noncomputable section

namespace V0099Cert

open DMFTFoundations

theorem v0099_ngq_step09_compact_measure_pole_elimination
    (N B : ℕ) (m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (a Q rhoFun : ℕ → ℝ)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hQ : ∀ b, b < N → 0 ≤ Q b)
    (hrho_def : ∀ b,
      rhoFun b = rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 (a b)) :
    (∀ b, 0 < rhoFun b ∧ rhoFun b ≤ (4 / 3 : ℝ)) ∧
    ((1 : ℝ) / (1 - (1 / 4)) = 4 / 3) ∧
    (sumN N (fun b => Q b * rhoFun b) ≤ (4 / 3) * sumN N Q) ∧
    (Nat.rec (motive := fun _ => ℝ) (1 : ℝ)
        (fun k acc => acc * (rhoFun k) ^ 2) B ≤
      (4 / 3 : ℝ) ^ (2 * B)) := by
  have hper : ∀ b, 0 < rhoFun b ∧ rhoFun b ≤ (4 / 3 : ℝ) := by
    intro b
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a b)
      (by norm_num) (by norm_num) hspi hsmu0
    dsimp only at h43
    rcases h43 with ⟨_, h_bounds, _, _⟩
    have hpos0 :
        0 < rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 (a b) :=
      h_bounds.1
    have hle0 :
        rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 (a b) ≤
          1 / (1 - (1 / 4 : ℝ)) := h_bounds.2
    have hconst' : (1 : ℝ) / (1 - (1 / 4)) = 4 / 3 := by norm_num
    have hle :
        rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 (a b) ≤
          (4 / 3 : ℝ) := by
      rwa [hconst'] at hle0
    have hdefb := hrho_def b
    rw [hdefb]
    exact ⟨hpos0, hle⟩
  have hconst43 : (1 : ℝ) / (1 - (1 / 4)) = 4 / 3 := by norm_num
  have hSN : ∀ (n : ℕ) (g : ℕ → ℝ),
      (∀ i, i < n → 0 ≤ g i) → 0 ≤ sumN n g := by
    intro n
    induction n with
    | zero =>
        intro g hg
        simp [sumN]
    | succ n ih =>
        intro g hg
        have h1 : 0 ≤ sumN n g :=
          ih g (fun i hi => hg i (Nat.lt_trans hi (Nat.lt_succ_self n)))
        have h2 : 0 ≤ g n := hg n (Nat.lt_succ_self n)
        have hsum : sumN (n + 1) g = sumN n g + g n := by
          simp [sumN, Finset.sum_range_succ]
        rw [hsum]
        exact add_nonneg h1 h2
  have hweighted :
      sumN N (fun b => Q b * rhoFun b) ≤ (4 / 3) * sumN N Q := by
    let gap : ℕ → ℝ := fun b => (4 / 3) * Q b - Q b * rhoFun b
    have hgap_nonneg : ∀ b, b < N → 0 ≤ gap b := by
      intro b hb
      have hρle : rhoFun b ≤ (4 / 3 : ℝ) := (hper b).2
      have hQb : 0 ≤ Q b := hQ b hb
      have hpoint : Q b * rhoFun b ≤ (4 / 3) * Q b := by
        calc
          Q b * rhoFun b ≤ Q b * (4 / 3) :=
            mul_le_mul_of_nonneg_left hρle hQb
          _ = (4 / 3) * Q b := by ring
      dsimp [gap]
      exact sub_nonneg.mpr hpoint
    have hsnonneg : 0 ≤ sumN N gap := hSN N gap hgap_nonneg
    have hsum_minus :
        sumN N gap =
          sumN N (fun b => (4 / 3) * Q b) -
            sumN N (fun b => Q b * rhoFun b) := by
      dsimp [gap]
      exact sumN_minus N (fun b => (4 / 3) * Q b)
        (fun b => Q b * rhoFun b)
    have hsum_scale :
        sumN N (fun b => (4 / 3) * Q b) = (4 / 3) * sumN N Q :=
      sumN_scale_l N (4 / 3) Q
    rw [hsum_minus, hsum_scale] at hsnonneg
    linarith
  have hprod :
      ∀ k,
        Nat.rec (motive := fun _ => ℝ) (1 : ℝ)
            (fun j acc => acc * (rhoFun j) ^ 2) k ≤
          (4 / 3 : ℝ) ^ (2 * k) := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        have hρle : rhoFun k ≤ (4 / 3 : ℝ) := (hper k).2
        have hρpos : 0 < rhoFun k := (hper k).1
        have hsq_le : (rhoFun k) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
          have hmul :
              rhoFun k * rhoFun k ≤ (4 / 3 : ℝ) * (4 / 3) :=
            mul_le_mul hρle hρle (le_of_lt hρpos)
              (by norm_num : (0 : ℝ) ≤ 4 / 3)
          simpa [pow_two] using hmul
        have hrec :
            Nat.rec (motive := fun _ => ℝ) (1 : ℝ)
                (fun j acc => acc * (rhoFun j) ^ 2) (Nat.succ k) =
              Nat.rec (motive := fun _ => ℝ) (1 : ℝ)
                (fun j acc => acc * (rhoFun j) ^ 2) k * (rhoFun k) ^ 2 := rfl
        rw [hrec]
        change Nat.rec (motive := fun _ => ℝ) (1 : ℝ)
            (fun j acc => acc * (rhoFun j) ^ 2) k * (rhoFun k) ^ 2 ≤
          (4 / 3 : ℝ) ^ (2 * (k + 1))
        have hmul2 :
            (Nat.rec (motive := fun _ => ℝ) (1 : ℝ)
                (fun j acc => acc * (rhoFun j) ^ 2) k) * (rhoFun k) ^ 2 ≤
              (4 / 3 : ℝ) ^ (2 * k) * (4 / 3 : ℝ) ^ 2 := by
          exact mul_le_mul ih hsq_le (sq_nonneg (rhoFun k))
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (2 * k))
        have hexp : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [hexp, pow_add]
        exact hmul2
  exact ⟨hper, hconst43, hweighted, hprod B⟩

end V0099Cert
