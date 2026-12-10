import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

theorem v0036_ngq_step09_compact_measure_pole_elimination
    (sig_pi sig_mu tau xi B_tau : ℝ)
    (hpi : 0 < sig_pi) (hmu_gt : sig_pi < sig_mu)
    (hB : |tau| ≤ B_tau) :
    0 < sig_mu ^ 2 - sig_pi ^ 2 ∧
    sig_pi < sig_mu ∧
    (Real.log (sig_mu / sig_pi) -
        (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
      Real.log (sig_mu / sig_pi) -
        (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    (Real.log (sig_mu / sig_pi) -
        (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) ≤
      Real.log (sig_mu / sig_pi) +
        B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    (Real.exp (Real.log (sig_mu / sig_pi) -
        (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ≤
      (sig_mu / sig_pi) *
        Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) ∧
    (Real.log (5 / 4 : ℝ) - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2 =
      Real.log (5 / 4 : ℝ) +
        ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2)) := by
  have hmu_pos : 0 < sig_mu := lt_trans hpi hmu_gt
  have hdelta_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2 := by
    have hdiff : 0 < sig_mu - sig_pi := sub_pos.mpr hmu_gt
    have hsum : 0 < sig_mu + sig_pi := add_pos hmu_pos hpi
    have hprod : 0 < (sig_mu - sig_pi) * (sig_mu + sig_pi) :=
      mul_pos hdiff hsum
    nlinarith
  have hdelta_ne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hdelta_pos
  have hsigpi_ne : sig_pi ≠ 0 := ne_of_gt hpi
  have hsigpi_sq_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi_ne
  have htwo_pi_ne : (2 * sig_pi ^ 2 : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) hsigpi_sq_ne
  have htwo_delta_ne : (2 * (sig_mu ^ 2 - sig_pi ^ 2) : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) hdelta_ne
  have hlog_identity :
      Real.log (sig_mu / sig_pi) -
          (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
        Real.log (sig_mu / sig_pi) -
          (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    field_simp [hdelta_ne, hsigpi_ne, hsigpi_sq_ne, htwo_pi_ne, htwo_delta_ne]
    ring
  have hB_nonneg : 0 ≤ B_tau := le_trans (abs_nonneg tau) hB
  have htau_sq_le : tau ^ 2 ≤ B_tau ^ 2 := by
    have hle1 : -B_tau ≤ tau := (abs_le.mp hB).1
    have hle2 : tau ≤ B_tau := (abs_le.mp hB).2
    have hprod : 0 ≤ (B_tau - tau) * (B_tau + tau) := by
      apply mul_nonneg
      · exact sub_nonneg.mpr hle2
      · linarith
    nlinarith [hprod]
  have hlog_bound :
      Real.log (sig_mu / sig_pi) -
          (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) ≤
        Real.log (sig_mu / sig_pi) +
          B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    have hden_delta_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2) := by
      nlinarith [hdelta_pos]
    have htau_div :
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) ≤
          B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
      have hfac : 0 ≤ 1 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) :=
        div_nonneg zero_le_one (le_of_lt hden_delta_pos)
      have hmul := mul_le_mul_of_nonneg_left htau_sq_le hfac
      calc
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) =
            (1 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) * tau ^ 2 := by ring
        _ ≤ (1 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) * B_tau ^ 2 := hmul
        _ = B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by ring
    have hpi_sq_pos : 0 < sig_pi ^ 2 := pow_pos hpi 2
    have hden_pi_pos : 0 < 2 * sig_pi ^ 2 := by
      nlinarith [hpi_sq_pos]
    have hcoef_nonneg :
        0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) :=
      div_nonneg (le_of_lt hdelta_pos) (le_of_lt hden_pi_pos)
    have hS_nonneg :
        0 ≤ (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
      sq_nonneg _
    have hterm_nonneg :
        0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
      mul_nonneg hcoef_nonneg hS_nonneg
    have hterm_nonpos :
        -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2) ≤ 0 :=
      neg_nonpos.mpr hterm_nonneg
    have hinside :
        -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2) +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) ≤
        0 + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) :=
      add_le_add hterm_nonpos htau_div
    calc
      Real.log (sig_mu / sig_pi) -
          (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
          = Real.log (sig_mu / sig_pi) +
              (-((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
                (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2) +
              tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by ring
      _ ≤ Real.log (sig_mu / sig_pi) +
            (0 + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) :=
          add_le_add_left hinside (Real.log (sig_mu / sig_pi))
      _ = Real.log (sig_mu / sig_pi) +
            B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by ring
  have h_exp_bound :
      Real.exp (Real.log (sig_mu / sig_pi) -
          (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ≤
        (sig_mu / sig_pi) *
          Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
    have hratio_pos : 0 < sig_mu / sig_pi := div_pos hmu_pos hpi
    have hexp_le :
        Real.exp (Real.log (sig_mu / sig_pi) -
            (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
              (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
            tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ≤
          Real.exp (Real.log (sig_mu / sig_pi) +
            B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) :=
      Real.exp_le_exp.mpr hlog_bound
    calc
      Real.exp (Real.log (sig_mu / sig_pi) -
          (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ≤
          Real.exp (Real.log (sig_mu / sig_pi) +
            B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := hexp_le
      _ = Real.exp (Real.log (sig_mu / sig_pi)) *
            Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
          rw [Real.exp_add]
      _ = (sig_mu / sig_pi) *
            Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
          rw [Real.exp_log hratio_pos]
  have hcanon :
      Real.log (5 / 4 : ℝ) - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
          (25 / 18 : ℝ) * tau ^ 2 =
        Real.log (5 / 4 : ℝ) +
          ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2) := by
    ring
  exact And.intro hdelta_pos
    (And.intro hmu_gt
      (And.intro hlog_identity
        (And.intro hlog_bound
          (And.intro h_exp_bound hcanon))))

end V0036Cert
