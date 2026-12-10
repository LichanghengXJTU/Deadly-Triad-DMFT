import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step09_compact_measure_pole_elimination
    (sig_pi sig_mu tau xi B_tau : ℝ)
    (hsig : sig_mu > sig_pi)
    (hsigpi : sig_pi > 0)
    (hB : |tau| ≤ B_tau) :
    (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
        (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2) =
      Real.log (sig_mu / sig_pi) +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) -
        (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2) ∧
    (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
        (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2) ≤
      Real.log (sig_mu / sig_pi) +
        B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    (0 < Real.exp (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
        (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))) ∧
    (Real.exp (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
        (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)) ≤
      (sig_mu / sig_pi) *
        Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) := by
  have hsigmu_pos : 0 < sig_mu := lt_trans hsigpi hsig
  have hDelta_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2 := by
    have hfac : (sig_mu - sig_pi) * (sig_mu + sig_pi) =
        sig_mu ^ 2 - sig_pi ^ 2 := by ring
    rw [← hfac]
    exact mul_pos (sub_pos.mpr hsig) (add_pos hsigmu_pos hsigpi)
  have hDelta_ne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hDelta_pos
  have hsigpi_ne : sig_pi ≠ 0 := ne_of_gt hsigpi
  have hsigpi_sq_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi_ne
  have htwo_sigpi_sq_ne : 2 * sig_pi ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) hsigpi_sq_ne
  have htwo_Delta_ne : 2 * (sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hDelta_ne
  have hEq :
      Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
          (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2) =
        Real.log (sig_mu / sig_pi) +
            tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) -
          (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 := by
    field_simp [hsigpi_ne, hsigpi_sq_ne, hDelta_ne, htwo_sigpi_sq_ne, htwo_Delta_ne]
    ring
  have hcoef_nonneg : 0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) := by
    apply div_nonneg
    · exact le_of_lt hDelta_pos
    · have hsqpi : 0 ≤ sig_pi ^ 2 := sq_nonneg sig_pi
      nlinarith
  have hterm_nonneg :
      0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) *
        (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
    mul_nonneg hcoef_nonneg (sq_nonneg _)
  have hlog_le_tau :
      Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
          (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2) ≤
        Real.log (sig_mu / sig_pi) +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    rw [hEq]
    nlinarith [hterm_nonneg]
  have hB_nonneg : 0 ≤ B_tau := le_trans (abs_nonneg tau) hB
  have htau_le_B : tau ≤ B_tau := (abs_le.mp hB).2
  have hneg_le_tau : -B_tau ≤ tau := (abs_le.mp hB).1
  have hBsq : tau ^ 2 ≤ B_tau ^ 2 := by
    have h1 : 0 ≤ B_tau - tau := by linarith
    have h2 : 0 ≤ B_tau + tau := by linarith
    have hprod : 0 ≤ (B_tau - tau) * (B_tau + tau) := mul_nonneg h1 h2
    nlinarith [hprod]
  have htwoDelta_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2) :=
    mul_pos (by norm_num) hDelta_pos
  have htau_div_le :
      tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) ≤
        B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    rw [div_le_div_iff htwoDelta_pos htwoDelta_pos]
    exact mul_le_mul_of_nonneg_right hBsq (le_of_lt htwoDelta_pos)
  have hlog_le_B :
      Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
          (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2) ≤
        Real.log (sig_mu / sig_pi) +
          B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    calc
      Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
          (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
          ≤ Real.log (sig_mu / sig_pi) +
              tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := hlog_le_tau
      _ ≤ Real.log (sig_mu / sig_pi) +
              B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
            linarith [htau_div_le]
  refine ⟨hEq, hlog_le_B, ?_, ?_⟩
  · exact Real.exp_pos _
  · have hratio_pos : 0 < sig_mu / sig_pi := div_pos hsigmu_pos hsigpi
    have hexp_le :
        Real.exp (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2 -
            (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)) ≤
          Real.exp (Real.log (sig_mu / sig_pi) +
            B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) :=
      Real.exp_le_exp.mpr hlog_le_B
    have hexp_eq :
        Real.exp (Real.log (sig_mu / sig_pi) +
            B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) =
          (sig_mu / sig_pi) *
            Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
      rw [Real.exp_add, Real.exp_log hratio_pos]
    rw [hexp_eq] at hexp_le
    exact hexp_le

end V0032Cert
