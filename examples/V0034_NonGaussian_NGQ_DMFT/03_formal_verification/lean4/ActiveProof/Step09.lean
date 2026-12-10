import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step09_compact_measure_pole_elimination
    (sig_mu sig_pi tau xi B_tau : ℝ)
    (hpi_pos : 0 < sig_pi)
    (hmu_gt_pi : sig_pi < sig_mu)
    (hB : |tau| ≤ B_tau) :
    (Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * xi ^ 2 -
        (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
      = Real.log (sig_mu / sig_pi) -
          ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2) ∧
    (Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * xi ^ 2 -
        (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
      ≤ Real.log (sig_mu / sig_pi) +
          B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    (Real.exp (Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * xi ^ 2 -
        (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2))
      ≤ Real.exp (Real.log (sig_mu / sig_pi) +
          B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) := by
  have hpi_ne : sig_pi ≠ 0 := ne_of_gt hpi_pos
  have hmu_pos : 0 < sig_mu := lt_trans hpi_pos hmu_gt_pi
  have hmu_ne : sig_mu ≠ 0 := ne_of_gt hmu_pos
  have hsq_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi_ne
  have hdiff_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2 := by
    have hsum_pos : 0 < sig_mu + sig_pi := by linarith
    have hsub_pos : 0 < sig_mu - sig_pi := sub_pos.mpr hmu_gt_pi
    have hprod_pos : 0 < (sig_mu - sig_pi) * (sig_mu + sig_pi) :=
      mul_pos hsub_pos hsum_pos
    nlinarith [hprod_pos]
  have hdiff_ne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hdiff_pos
  have hdiff_sq_ne : (sig_mu ^ 2 - sig_pi ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hdiff_ne
  have h2pi_ne : 2 * sig_pi ^ 2 ≠ 0 := by
    exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsq_ne
  have h2diff_ne : 2 * (sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hdiff_ne
  have hlog_identity :
      Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * xi ^ 2 -
          (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
        = Real.log (sig_mu / sig_pi) -
            ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
              (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
            tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    field_simp [hpi_ne, hmu_ne, hsq_ne, hdiff_ne, hdiff_sq_ne, h2pi_ne, h2diff_ne]
    ring
  have hcanon :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
          (25 / 18 : ℝ) * tau ^ 2 := by
    ring
  have hsq_nonneg :
      0 ≤ (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
    sq_nonneg _
  have hcoeff_nonneg :
      0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) := by
    apply div_nonneg
    · exact le_of_lt hdiff_pos
    · have hpi_sq_pos : 0 < sig_pi ^ 2 := sq_pos_of_pos hpi_pos
      nlinarith
  have hterm_nonpos :
      - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 ≤ 0 := by
    have hmul_nonneg :
        0 ≤ ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
      mul_nonneg hcoeff_nonneg hsq_nonneg
    nlinarith
  have hle1 :
      Real.log (sig_mu / sig_pi) + (1 / 2 : ℝ) * xi ^ 2 -
          (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
        ≤ Real.log (sig_mu / sig_pi) +
            tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    rw [hlog_identity]
    linarith
  have htau_sq : tau ^ 2 ≤ B_tau ^ 2 := by
    have h_abs_sq : |tau| ^ 2 ≤ B_tau ^ 2 := by
      have h1 : 0 ≤ B_tau - |tau| := by linarith
      have h2 : 0 ≤ B_tau + |tau| := by linarith [abs_nonneg tau]
      have hprod : 0 ≤ (B_tau - |tau|) * (B_tau + |tau|) :=
        mul_nonneg h1 h2
      nlinarith [hprod]
    rwa [sq_abs] at h_abs_sq
  have hden2_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2) := by
    nlinarith [hdiff_pos]
  have hdiv_le :
      tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) ≤
        B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    exact div_le_div_of_nonneg_right htau_sq (le_of_lt hden2_pos)
  have hle2 :
      Real.log (sig_mu / sig_pi) +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        ≤ Real.log (sig_mu / sig_pi) +
            B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    linarith
  refine And.intro hlog_identity (And.intro hcanon (And.intro ?_ ?_))
  · exact le_trans hle1 hle2
  · exact Real.exp_le_exp.mpr (le_trans hle1 hle2)

end V0034Cert

end
