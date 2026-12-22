import DMFTFoundations

noncomputable section

namespace V0106Cert

open DMFTFoundations

def Step09_prodB : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | n + 1, f => Step09_prodB n f * f n

def Step09_L (m_pi m_mu0 sig_pi sig_mu0 : ℝ) (p : Param4) : ℕ → ℝ :=
  fun i => likelihood_pi_over_mu0 sig_pi sig_mu0
    (p.p4_w i - m_pi) (p.p4_w i - m_mu0)

def Step09_rho (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ) (p : Param4) : ℕ → ℝ :=
  fun i => rho_mix_rational eps (Step09_L m_pi m_mu0 sig_pi sig_mu0 p i)

def Step09_pi (m_pi sig_pi : ℝ) (p : Param4) : ℕ → ℝ :=
  fun i => gauss_pdf m_pi sig_pi (p.p4_w i)

def Step09_mu (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ) (p : Param4) : ℕ → ℝ :=
  fun i => mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (p.p4_w i)

theorem v0106_ngq_step09_compact_measure_pole_elimination
    (N B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 gamma : ℝ)
    (p : Param4) (Q : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1) (heps14 : eps = (1 : ℝ) / 4)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hQnonneg : ∀ i, i < N → 0 ≤ Q i) :
    (∀ i, i < N →
      0 < Step09_L m_pi m_mu0 sig_pi sig_mu0 p i ∧
      0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i ∧
      Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i ≤ (4 : ℝ) / 3 ∧
      Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
        Step09_L m_pi m_mu0 sig_pi sig_mu0 p i /
          ((1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps) ∧
      (1 / (1 - eps) - Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
        eps / ((1 - eps) *
          ((1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps))) ∧
      eps ≤ (1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps ∧
      Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 p i *
          Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
        Step09_pi m_pi sig_pi p i ∧
      Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 p i *
          (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2 ≤
        ((4 : ℝ) / 3) * Step09_pi m_pi sig_pi p i) ∧
    (1 / (1 - eps) = (4 : ℝ) / 3) ∧
    (sumN N (fun i => Q i * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2) ≤
      ((4 : ℝ) / 3) ^ 2 * sumN N Q) ∧
    (gamma ^ 2 *
        sumN N (fun i => Q i * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2) ≤
      gamma ^ 2 * (((4 : ℝ) / 3) ^ 2 * sumN N Q)) ∧
    (∀ rb : ℕ → ℝ,
      (∀ b, b < B → 0 ≤ rb b ∧ rb b ≤ (4 : ℝ) / 3) →
      Step09_prodB B (fun b => (rb b) ^ 2) ≤ ((4 : ℝ) / 3) ^ (2 * B)) ∧
    ((1 / (1 - eps)) ^ (2 * B) = ((4 : ℝ) / 3) ^ (2 * B)) := by
  have hupper : (1 : ℝ) / (1 - eps) = (4 : ℝ) / 3 := by
    rw [heps14]
    norm_num
  have hone : 0 < 1 - eps := by linarith
  have hone_ne : (1 - eps) ≠ 0 := ne_of_gt hone
  have hpoint :
      ∀ i, i < N →
        0 < Step09_L m_pi m_mu0 sig_pi sig_mu0 p i ∧
        0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i ∧
        Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i ≤ (4 : ℝ) / 3 ∧
        Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
          Step09_L m_pi m_mu0 sig_pi sig_mu0 p i /
            ((1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps) ∧
        (1 / (1 - eps) - Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
          eps / ((1 - eps) *
            ((1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps))) ∧
        eps ≤ (1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps ∧
        Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 p i *
            Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
          Step09_pi m_pi sig_pi p i ∧
        Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 p i *
            (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2 ≤
          ((4 : ℝ) / 3) * Step09_pi m_pi sig_pi p i := by
    intro i hi
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      eps m_pi m_mu0 sig_pi sig_mu0 (p.p4_w i) heps0 heps1 hspi hsmu0
    dsimp only at h43
    have hrho_val :
        Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
          rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (p.p4_w i) := by
      simpa only [Step09_rho, Step09_L] using h43.1.symm
    have hLpos : 0 < Step09_L m_pi m_mu0 sig_pi sig_mu0 p i := by
      unfold Step09_L likelihood_pi_over_mu0
      positivity
    have hDpos :
        0 < (1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps :=
      add_pos (mul_pos hone hLpos) heps0
    have hDne :
        (1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps ≠ 0 :=
      ne_of_gt hDpos
    have hrho_pos :
        0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i := by
      simpa only [hrho_val] using h43.2.1.1
    have hrho_le :
        Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i ≤ (4 : ℝ) / 3 := by
      have hb := h43.2.1.2
      rw [hupper] at hb
      simpa only [hrho_val] using hb
    have hrho_rat :
        Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
          Step09_L m_pi m_mu0 sig_pi sig_mu0 p i /
            ((1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps) := by
      unfold Step09_rho rho_mix_rational
      rfl
    have hgap :
        1 / (1 - eps) - Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
          eps / ((1 - eps) *
            ((1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps)) := by
      rw [hrho_rat]
      field_simp [hone_ne, hDne] <;> ring
    have hden :
        eps ≤ (1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i + eps := by
      have hmul_nonneg : 0 ≤ (1 - eps) * Step09_L m_pi m_mu0 sig_pi sig_mu0 p i :=
        le_of_lt (mul_pos hone hLpos)
      linarith
    have hmu_ident :
        Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 p i *
            Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i =
          Step09_pi m_pi sig_pi p i := by
      have hh := h43.2.2.2.1
      simpa only [Step09_mu, Step09_pi, hrho_val] using hh
    have hmu_sq :
        Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 p i *
            (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2 ≤
          ((4 : ℝ) / 3) * Step09_pi m_pi sig_pi p i := by
      have hh := h43.2.2.2.2
      rw [hupper] at hh
      simpa only [Step09_mu, Step09_pi, hrho_val] using hh
    exact ⟨hLpos, hrho_pos, hrho_le, hrho_rat, hgap, hden, hmu_ident, hmu_sq⟩
  have hsum_mono : ∀ (n : ℕ) (f g : ℕ → ℝ),
      (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n
    induction n with
    | zero =>
        intro f g _
        simp [sumN]
    | succ n ih =>
        intro f g hfg
        have hrec : sumN n f ≤ sumN n g :=
          ih f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
        have hlast : f n ≤ g n := hfg n (Nat.lt_succ_self n)
        simp [sumN]
        linarith
  have hQpoint :
      ∀ i, i < N →
        Q i * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2 ≤
          ((4 : ℝ) / 3) ^ 2 * Q i := by
    intro i hi
    have hp := hpoint i hi
    have hrho_nonneg : 0 ≤ Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i :=
      le_of_lt hp.2.1
    have hrho_le :
        Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i ≤ (4 : ℝ) / 3 :=
      hp.2.2.1
    have hsq : (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2 ≤ ((4 : ℝ) / 3) ^ 2 := by
      have hmul := mul_le_mul hrho_le hrho_le hrho_nonneg
        (by norm_num : (0 : ℝ) ≤ (4 : ℝ) / 3)
      simpa only [pow_two] using hmul
    have hmul := mul_le_mul_of_nonneg_left hsq (hQnonneg i hi)
    calc
      Q i * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2 ≤
          Q i * ((4 : ℝ) / 3) ^ 2 := hmul
      _ = ((4 : ℝ) / 3) ^ 2 * Q i := by ring
  have hsumQ0 :
      sumN N (fun i => Q i * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2) ≤
        sumN N (fun i => ((4 : ℝ) / 3) ^ 2 * Q i) :=
    hsum_mono N _ _ hQpoint
  have hsumQ :
      sumN N (fun i => Q i * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2) ≤
        ((4 : ℝ) / 3) ^ 2 * sumN N Q := by
    rw [sumN_scale_l N (((4 : ℝ) / 3) ^ 2) Q] at hsumQ0
    exact hsumQ0
  have hgamma_bound :
      gamma ^ 2 *
          sumN N (fun i => Q i * (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 p i) ^ 2) ≤
        gamma ^ 2 * (((4 : ℝ) / 3) ^ 2 * sumN N Q) :=
    mul_le_mul_of_nonneg_left hsumQ (sq_nonneg gamma)
  have hprod_bound : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∀ b, b < n → 0 ≤ f b ∧ f b ≤ ((4 : ℝ) / 3) ^ 2) →
      Step09_prodB n f ≤ (((4 : ℝ) / 3) ^ 2) ^ n := by
    intro n
    induction n with
    | zero =>
        intro f _
        simp [Step09_prodB]
    | succ n ih =>
        intro f hf
        have hrec : Step09_prodB n f ≤ (((4 : ℝ) / 3) ^ 2) ^ n :=
          ih f (fun b hb => hf b (Nat.lt_succ_of_lt hb))
        have hlast := hf n (Nat.lt_succ_self n)
        have hpow_nonneg : (0 : ℝ) ≤ (((4 : ℝ) / 3) ^ 2) ^ n := by
          exact pow_nonneg (by norm_num : (0 : ℝ) ≤ ((4 : ℝ) / 3) ^ 2) n
        have hmul := mul_le_mul hrec hlast.2 hlast.1 hpow_nonneg
        simpa only [Step09_prodB, pow_succ] using hmul
  have hprod_concl : ∀ rb : ℕ → ℝ,
      (∀ b, b < B → 0 ≤ rb b ∧ rb b ≤ (4 : ℝ) / 3) →
      Step09_prodB B (fun b => (rb b) ^ 2) ≤ ((4 : ℝ) / 3) ^ (2 * B) := by
    intro rb hrb
    have hf : ∀ b, b < B → 0 ≤ (rb b) ^ 2 ∧ (rb b) ^ 2 ≤ ((4 : ℝ) / 3) ^ 2 := by
      intro b hb
      have hbnd := hrb b hb
      have hsq : (rb b) ^ 2 ≤ ((4 : ℝ) / 3) ^ 2 := by
        have hmul := mul_le_mul hbnd.2 hbnd.2 hbnd.1
          (by norm_num : (0 : ℝ) ≤ (4 : ℝ) / 3)
        simpa only [pow_two] using hmul
      exact ⟨sq_nonneg (rb b), hsq⟩
    have hp := hprod_bound B (fun b => (rb b) ^ 2) hf
    rw [pow_mul]
    exact hp
  have hpow_concl : (1 / (1 - eps)) ^ (2 * B) = ((4 : ℝ) / 3) ^ (2 * B) := by
    rw [heps14]
    norm_num
  exact ⟨hpoint, hupper, hsumQ, hgamma_bound, hprod_concl, hpow_concl⟩

end V0106Cert
