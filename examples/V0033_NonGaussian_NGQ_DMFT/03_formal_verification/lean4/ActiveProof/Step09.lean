import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step09_compact_measure_pole_elimination
    (sig_pi sig_mu tau B_tau xi : ℝ)
    (hsig_pi : 0 < sig_pi) (_hsig_mu : 0 < sig_mu)
    (hDelta : 0 < sig_mu ^ 2 - sig_pi ^ 2)
    (htau : |tau| ≤ B_tau) :
    (Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * xi ^ 2
        - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
      = Real.log (sig_mu / sig_pi)
        - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧ (∀ y : ℝ,
        Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * y ^ 2
          - (sig_mu * y + tau) ^ 2 / (2 * sig_pi ^ 2)
        ≤ Real.log (sig_mu / sig_pi)
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧ (Real.log (sig_mu / sig_pi)
          + (1 / 2 : ℝ) * (- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
          - (sig_mu * (- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) + tau) ^ 2
              / (2 * sig_pi ^ 2)
        = Real.log (sig_mu / sig_pi)
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧ (Real.log (sig_mu / sig_pi)
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        ≤ Real.log (sig_mu / sig_pi)
          + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧ ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2) := by
  have hD : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hDelta
  have hsp : sig_pi ≠ 0 := ne_of_gt hsig_pi
  have hsp2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsp
  have hden_sp : (2 : ℝ) * sig_pi ^ 2 ≠ 0 := by
    exact mul_ne_zero (by norm_num) hsp2
  have hden_D : (2 : ℝ) * (sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 := by
    exact mul_ne_zero (by norm_num) hD
  have hcore : ∀ y : ℝ,
      (1 / 2 : ℝ) * y ^ 2 - (sig_mu * y + tau) ^ 2 / (2 * sig_pi ^ 2)
        = - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
              (y + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    intro y
    field_simp [hsp2, hden_sp, hden_D, hD] <;> ring
  have hfull : ∀ y : ℝ,
      Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * y ^ 2
        - (sig_mu * y + tau) ^ 2 / (2 * sig_pi ^ 2)
      = Real.log (sig_mu / sig_pi)
        - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (y + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    intro y
    have h := hcore y
    calc
      Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * y ^ 2
          - (sig_mu * y + tau) ^ 2 / (2 * sig_pi ^ 2)
          = Real.log (sig_mu / sig_pi) +
              ((1 / 2 : ℝ) * y ^ 2
                - (sig_mu * y + tau) ^ 2 / (2 * sig_pi ^ 2)) := by ring
      _ = Real.log (sig_mu / sig_pi) +
              (- ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
                  (y + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
                + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by rw [h]
      _ = Real.log (sig_mu / sig_pi)
            - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
                (y + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
            + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by ring
  have hcoef_nonneg :
      0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) := by
    have hden_pos : 0 < 2 * sig_pi ^ 2 := by
      exact mul_pos (show (0 : ℝ) < 2 by norm_num) (pow_pos hsig_pi 2)
    exact div_nonneg (le_of_lt hDelta) (le_of_lt hden_pos)
  have hpoint : ∀ y : ℝ,
      Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * y ^ 2
        - (sig_mu * y + tau) ^ 2 / (2 * sig_pi ^ 2)
      ≤ Real.log (sig_mu / sig_pi)
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    intro y
    have hsq_nonneg :
        0 ≤ (y + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
      sq_nonneg _
    have hmul_nonneg :
        0 ≤ ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (y + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
      mul_nonneg hcoef_nonneg hsq_nonneg
    calc
      Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * y ^ 2
          - (sig_mu * y + tau) ^ 2 / (2 * sig_pi ^ 2)
          = Real.log (sig_mu / sig_pi)
            - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
                (y + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
            + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := hfull y
      _ ≤ Real.log (sig_mu / sig_pi)
            + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
          nlinarith [hmul_nonneg]
  have hsum0 :
      (- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) +
        sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2) = 0 := by
    field_simp [hD] <;> ring
  have hsq0 :
      ((- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) +
        sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 = 0 := by
    rw [hsum0]
    norm_num
  have hwit :
      Real.log (sig_mu / sig_pi)
        + (1 / 2 : ℝ) * (- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
        - (sig_mu * (- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) + tau) ^ 2
            / (2 * sig_pi ^ 2)
      = Real.log (sig_mu / sig_pi)
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    have h := hfull (- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2))
    calc
      Real.log (sig_mu / sig_pi)
        + (1 / 2 : ℝ) * (- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
        - (sig_mu * (- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) + tau) ^ 2
            / (2 * sig_pi ^ 2)
          = Real.log (sig_mu / sig_pi)
            - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
                ((- sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) +
                  sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
            + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := h
      _ = Real.log (sig_mu / sig_pi)
            - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) * 0
            + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by rw [hsq0]
      _ = Real.log (sig_mu / sig_pi)
            + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by ring
  have htau_sq : tau ^ 2 ≤ B_tau ^ 2 := by
    have hB : 0 ≤ B_tau := le_trans (abs_nonneg tau) htau
    have hprod : 0 ≤ (B_tau - |tau|) * (B_tau + |tau|) := by
      exact mul_nonneg (sub_nonneg.mpr htau)
        (add_nonneg hB (abs_nonneg tau))
    have ha2 : |tau| ^ 2 ≤ B_tau ^ 2 := by
      nlinarith [hprod]
    rw [← sq_abs tau]
    exact ha2
  have hden2_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2) := by
    exact mul_pos (show (0 : ℝ) < 2 by norm_num) hDelta
  have hdiv :
      tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        ≤ B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    have hinv_nonneg :
        0 ≤ (2 * (sig_mu ^ 2 - sig_pi ^ 2))⁻¹ :=
      le_of_lt (inv_pos.mpr hden2_pos)
    calc
      tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
          = tau ^ 2 * (2 * (sig_mu ^ 2 - sig_pi ^ 2))⁻¹ := by
              rw [div_eq_mul_inv]
      _ ≤ B_tau ^ 2 * (2 * (sig_mu ^ 2 - sig_pi ^ 2))⁻¹ := by
              exact mul_le_mul_of_nonneg_right htau_sq hinv_nonneg
      _ = B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
              rw [div_eq_mul_inv]
  have hbound :
      Real.log (sig_mu / sig_pi)
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
      ≤ Real.log (sig_mu / sig_pi)
        + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    linarith [hdiv]
  constructor
  · exact hfull xi
  constructor
  · exact hpoint
  constructor
  · exact hwit
  constructor
  · exact hbound
  · ring_nf

end V0033Cert
