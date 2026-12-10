import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

theorem v0035_ngq_step09_compact_measure_pole_elimination
    (sig_pi sig_mu tau xi B_tau : ℝ)
    (hsp : 0 < sig_pi) (hsm : 0 < sig_mu)
    (hdelta : 0 < sig_mu ^ 2 - sig_pi ^ 2)
    (hB : 0 ≤ B_tau) (htau : |tau| ≤ B_tau) :
    (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2
        - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
      = Real.log (sig_mu / sig_pi)
        - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)
            * (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧ (Real.exp (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2
          - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
        ≤ (sig_mu / sig_pi) * Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
    ∧ ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ (0 < sig_mu / sig_pi) := by
  have hp2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsp)
  have hd : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hdelta
  have h2p : 2 * sig_pi ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hp2
  have h2d : 2 * (sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hd
  have hp2pos : 0 < sig_pi ^ 2 := by
    nlinarith [mul_pos hsp hsp]
  have hlog :
      Real.log (sig_mu / sig_pi) + xi ^ 2 / 2
          - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
        = Real.log (sig_mu / sig_pi)
          - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)
              * (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    field_simp [hd, hp2, h2p, h2d]
    ring
  have hcanon :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 := by
    ring
  have hpos : 0 < sig_mu / sig_pi := div_pos hsm hsp
  have htau_sq : tau ^ 2 ≤ B_tau ^ 2 := by
    have hle1 : -B_tau ≤ tau := (abs_le.mp htau).1
    have hle2 : tau ≤ B_tau := (abs_le.mp htau).2
    have hfac1 : 0 ≤ B_tau - tau := by linarith
    have hfac2 : 0 ≤ B_tau + tau := by linarith
    have hmul : 0 ≤ (B_tau - tau) * (B_tau + tau) := mul_nonneg hfac1 hfac2
    nlinarith [hmul, hB]
  have hstage :
      Real.log (sig_mu / sig_pi) + xi ^ 2 / 2
          - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
        ≤ Real.log (sig_mu / sig_pi)
          + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    rw [hlog]
    have hden2p_pos : 0 < 2 * sig_pi ^ 2 := by nlinarith [hp2pos]
    have hneg :
        - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2) ≤ 0 := by
      have hcoef :
          0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) :=
        div_nonneg (le_of_lt hdelta) (le_of_lt hden2p_pos)
      have hsquare :
          0 ≤ (xi + (sig_mu * tau) / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 := by
        exact sq_nonneg _
      have hprod := mul_nonneg hcoef hsquare
      nlinarith
    have htau_le :
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
          ≤ B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
      apply div_le_div_of_nonneg_right htau_sq
      nlinarith [hdelta]
    nlinarith [hneg, htau_le]
  have hbound :
      Real.exp (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2
          - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
        ≤ (sig_mu / sig_pi) * Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
    calc
      Real.exp (Real.log (sig_mu / sig_pi) + xi ^ 2 / 2
          - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
          ≤ Real.exp (Real.log (sig_mu / sig_pi)
              + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) :=
        Real.exp_le_exp.mpr hstage
      _ = (sig_mu / sig_pi) * Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
        rw [Real.exp_add, Real.exp_log hpos]
  refine ⟨hlog, ?_⟩
  refine ⟨hbound, ?_⟩
  exact ⟨hcanon, hpos⟩

end V0035Cert
