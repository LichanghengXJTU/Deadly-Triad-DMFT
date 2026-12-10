import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step09_compact_measure_pole_elimination
    (xi tau sig_mu sig_pi B_tau : ℝ)
    (hsigmu : 0 < sig_mu)
    (hsigpi : 0 < sig_pi)
    (hdelta : 0 < sig_mu ^ 2 - sig_pi ^ 2)
    (htau : |tau| ≤ B_tau) :
    (Real.log (sig_mu / sig_pi)
        + (xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
      = Real.log (sig_mu / sig_pi)
        + (tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
            - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
                (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2))
    ∧
    (Real.log (sig_mu / sig_pi)
        + (xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
      ≤ Real.log (sig_mu / sig_pi)
        + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧
    (Real.exp (Real.log (sig_mu / sig_pi)
        + (xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)))
      ≤ (sig_mu / sig_pi) *
          Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
    ∧
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -((9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2)
        + (25 / 18 : ℝ) * tau ^ 2) := by
  have hDpos : 0 < sig_mu ^ 2 - sig_pi ^ 2 := hdelta
  have hDne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hDpos
  have hp2ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsigpi)
  have hprincipal :
      xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
        = tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
          - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
              (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 := by
    field_simp [hDne, hp2ne]
    ring_nf
  have htau_sq_le : tau ^ 2 ≤ B_tau ^ 2 := by
    have htau_le : tau ≤ B_tau := (abs_le.mp htau).2
    have hneg_le : -B_tau ≤ tau := (abs_le.mp htau).1
    have hBminus : 0 ≤ B_tau - tau := sub_nonneg.mpr htau_le
    have hBplus : 0 ≤ B_tau + tau := by linarith
    have hprod : 0 ≤ (B_tau - tau) * (B_tau + tau) :=
      mul_nonneg hBminus hBplus
    nlinarith [hprod]
  have hp2pos : 0 < sig_pi ^ 2 := sq_pos_of_ne_zero (ne_of_gt hsigpi)
  have hdenp : 0 < 2 * sig_pi ^ 2 := by nlinarith
  have hdenDpos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2) := by nlinarith
  have hcoef_nonneg :
      0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) := by
    exact div_nonneg (le_of_lt hDpos) (le_of_lt hdenp)
  have hsquare_nonneg :
      0 ≤ (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
    sq_nonneg _
  have hprod_nonneg :
      0 ≤ ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
    mul_nonneg hcoef_nonneg hsquare_nonneg
  have hcomp_le :
      xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
        ≤ tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    rw [hprincipal]
    linarith
  have htau_div_le :
      tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        ≤ B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    exact div_le_div_of_nonneg_right htau_sq_le (le_of_lt hdenDpos)
  have hbound_alg :
      xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
        ≤ B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) :=
    le_trans hcomp_le htau_div_le
  have hbound_log :
      Real.log (sig_mu / sig_pi)
          + (xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
        ≤ Real.log (sig_mu / sig_pi)
          + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    linarith
  have hrho_bound :
      Real.exp (Real.log (sig_mu / sig_pi)
          + (xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)))
        ≤ (sig_mu / sig_pi) *
            Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
    have hmono :
        Real.exp (Real.log (sig_mu / sig_pi)
            + (xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)))
          ≤ Real.exp (Real.log (sig_mu / sig_pi)
            + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) :=
      Real.exp_le_exp.mpr hbound_log
    calc
      Real.exp (Real.log (sig_mu / sig_pi)
          + (xi ^ 2 / 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)))
          ≤ Real.exp (Real.log (sig_mu / sig_pi)
              + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := hmono
      _ = (sig_mu / sig_pi) *
            Real.exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
        rw [Real.exp_add, Real.exp_log (div_pos hsigmu hsigpi)]
  constructor
  · linarith [hprincipal]
  constructor
  · linarith [hbound_alg]
  constructor
  · exact hrho_bound
  · ring

end V0040Cert
