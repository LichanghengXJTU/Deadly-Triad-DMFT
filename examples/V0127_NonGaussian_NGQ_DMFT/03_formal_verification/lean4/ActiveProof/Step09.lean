import DMFTFoundations

noncomputable section

namespace V0127Cert

open DMFTFoundations

theorem v0127_ngq_step09_compact_measure_pole_elimination
    (N B Q : ℕ) (P : Param4)
    (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (a : ℕ → ℝ) :
    let w : ℕ → ℝ := fun i => (P.p4_w i) ^ 2
    let mu_i : ℕ → ℝ := fun i => mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a i)
    let pi_i : ℕ → ℝ := fun i => gauss_pdf m_pi sig_pi (a i)
    let rho_i : ℕ → ℝ := fun i => rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)
    let c : ℝ := 1 / (1 - eps)
    ((∀ i, i < Q → 0 < rho_i i ∧ rho_i i ≤ c) ∧
     (∀ i, i < Q → (rho_i i) ^ 2 ≤ c ^ 2) ∧
     (∀ i, i < Q → mu_i i * rho_i i = pi_i i) ∧
     (∀ i, i < Q → mu_i i * (rho_i i) ^ 2 ≤ c * pi_i i) ∧
     (sumN Q (fun i => w i * (mu_i i * rho_i i)) =
        sumN Q (fun i => w i * pi_i i)) ∧
     (sumN Q (fun i => w i * (mu_i i * (rho_i i) ^ 2)) ≤
        c * sumN Q (fun i => w i * pi_i i)) ∧
     ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
     (((1 : ℝ) / (1 - 1 / 4)) ^ (2 * B) = ((4 : ℝ) / 3) ^ (2 * B))) := by
  let w : ℕ → ℝ := fun i => (P.p4_w i) ^ 2
  let mu_i : ℕ → ℝ := fun i => mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a i)
  let pi_i : ℕ → ℝ := fun i => gauss_pdf m_pi sig_pi (a i)
  let rho_i : ℕ → ℝ := fun i => rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)
  let c : ℝ := 1 / (1 - eps)
  change
    ((∀ i, i < Q → 0 < rho_i i ∧ rho_i i ≤ c) ∧
     (∀ i, i < Q → (rho_i i) ^ 2 ≤ c ^ 2) ∧
     (∀ i, i < Q → mu_i i * rho_i i = pi_i i) ∧
     (∀ i, i < Q → mu_i i * (rho_i i) ^ 2 ≤ c * pi_i i) ∧
     (sumN Q (fun i => w i * (mu_i i * rho_i i)) =
        sumN Q (fun i => w i * pi_i i)) ∧
     (sumN Q (fun i => w i * (mu_i i * (rho_i i) ^ 2)) ≤
        c * sumN Q (fun i => w i * pi_i i)) ∧
     ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
     (((1 : ℝ) / (1 - 1 / 4)) ^ (2 * B) = ((4 : ℝ) / 3) ^ (2 * B)))
  have h1eps : 0 < 1 - eps := by linarith
  have hcpos : 0 < c := by
    change 0 < (1 : ℝ) / (1 - eps)
    exact one_div_pos.mpr h1eps
  have hpoint :
      ∀ i, i < Q →
        (0 < rho_i i ∧ rho_i i ≤ c) ∧
        ((rho_i i) ^ 2 ≤ c ^ 2) ∧
        (mu_i i * rho_i i = pi_i i) ∧
        (mu_i i * (rho_i i) ^ 2 ≤ c * pi_i i) := by
    intro i hi
    have h := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a i) heps0 heps1 hspi hsmu0
    dsimp only at h
    rcases h with ⟨_, hbound, _, hmu_eq, hmu_le⟩
    obtain ⟨hrpos, hrle⟩ := hbound
    have hcdiff : 0 ≤ c - rho_i i := by linarith
    have hcsum : 0 ≤ c + rho_i i := by linarith
    have hmul := mul_nonneg hcdiff hcsum
    have hsq : (rho_i i) ^ 2 ≤ c ^ 2 := by nlinarith [hmul]
    exact ⟨⟨hrpos, hrle⟩, hsq, hmu_eq, hmu_le⟩
  have hbound_all : ∀ i, i < Q → 0 < rho_i i ∧ rho_i i ≤ c :=
    fun i hi => (hpoint i hi).1
  have hsquare_all : ∀ i, i < Q → (rho_i i) ^ 2 ≤ c ^ 2 :=
    fun i hi => (hpoint i hi).2.1
  have hmueq_all : ∀ i, i < Q → mu_i i * rho_i i = pi_i i :=
    fun i hi => (hpoint i hi).2.2.1
  have hmule_all : ∀ i, i < Q → mu_i i * (rho_i i) ^ 2 ≤ c * pi_i i :=
    fun i hi => (hpoint i hi).2.2.2
  have hsum_eq :
      sumN Q (fun i => w i * (mu_i i * rho_i i)) =
        sumN Q (fun i => w i * pi_i i) := by
    apply sumN_ext
    intro i hi
    rw [hmueq_all i hi]
  have hsum_nonneg :
      ∀ (n : ℕ) (f : ℕ → ℝ), (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
    intro n
    induction n with
    | zero =>
        intro f hf
        simp [sumN]
    | succ n ih =>
        intro f hf
        have hprev : 0 ≤ sumN n f :=
          ih f (fun i hi => hf i (Nat.lt_trans hi (Nat.lt_succ_self n)))
        have hlast : 0 ≤ f n := hf n (Nat.lt_succ_self n)
        simp only [sumN]
        linarith
  have hres_nonneg :
      0 ≤ sumN Q (fun i => w i * (c * pi_i i - mu_i i * (rho_i i) ^ 2)) := by
    apply hsum_nonneg
    intro i hi
    have hwi : 0 ≤ w i := by
      change 0 ≤ (P.p4_w i) ^ 2
      exact sq_nonneg (P.p4_w i)
    have hdiff : 0 ≤ c * pi_i i - mu_i i * (rho_i i) ^ 2 := by
      linarith [hmule_all i hi]
    exact mul_nonneg hwi hdiff
  have hdecomp :
      sumN Q (fun i => w i * (mu_i i * (rho_i i) ^ 2)) +
        sumN Q (fun i => w i * (c * pi_i i - mu_i i * (rho_i i) ^ 2)) =
      sumN Q (fun i => c * (w i * pi_i i)) := by
    rw [← sumN_plus]
    apply sumN_ext
    intro i hi
    ring
  have hsumle_aux :
      sumN Q (fun i => w i * (mu_i i * (rho_i i) ^ 2))
        ≤ sumN Q (fun i => c * (w i * pi_i i)) := by
    rw [← hdecomp]
    linarith [hres_nonneg]
  have hsumle :
      sumN Q (fun i => w i * (mu_i i * (rho_i i) ^ 2))
        ≤ c * sumN Q (fun i => w i * pi_i i) := by
    have hscale := sumN_scale_l Q c (fun i => w i * pi_i i)
    rw [hscale] at hsumle_aux
    exact hsumle_aux
  have hcanon : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by
    have h := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (a 0) heps0 heps1 hspi hsmu0
    dsimp only at h
    rcases h with ⟨_, _, hcanon0, _, _⟩
    exact hcanon0
  have hcanonB :
      ((1 : ℝ) / (1 - 1 / 4)) ^ (2 * B) = ((4 : ℝ) / 3) ^ (2 * B) := by
    rw [hcanon]
  exact ⟨hbound_all, hsquare_all, hmueq_all, hmule_all, hsum_eq, hsumle, hcanon, hcanonB⟩

end V0127Cert
