import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step09_compact_measure_pole_elimination
    (sig_mu sig_pi tau xi B_tau logconst : ℝ)
    (hpi : 0 < sig_pi)
    (hD : 0 < sig_mu ^ 2 - sig_pi ^ 2)
    (hB : |tau| ≤ B_tau) :
    logconst + (1 / 2) * xi ^ 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
      ≤ logconst + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
  have hDne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hD
  have hpi_ne : sig_pi ≠ 0 := ne_of_gt hpi
  have hpi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi_ne
  have h2pi2 : (2 : ℝ) * sig_pi ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hpi2
  have h2D : (2 : ℝ) * (sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hDne
  have h1 : logconst + (1 / 2) * xi ^ 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)
      = logconst + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)
          * (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 := by
    field_simp [hDne, hpi_ne, hpi2, h2pi2, h2D]
    ring
  have h2 : logconst + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        - (logconst + (1 / 2) * xi ^ 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2))
       = (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)
          * (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
         + (B_tau ^ 2 - tau ^ 2) / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    rw [h1]
    field_simp [hDne, hpi_ne, hpi2, h2pi2, h2D]
    ring
  have _ : (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
       = -(9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2 := by
    ring
  have hB0 : 0 ≤ B_tau := le_trans (abs_nonneg tau) hB
  have htau2 : tau ^ 2 ≤ B_tau ^ 2 := by
    have hfac : (B_tau - |tau|) * (B_tau + |tau|) = B_tau ^ 2 - tau ^ 2 := by
      calc
        (B_tau - |tau|) * (B_tau + |tau|)
            = B_tau ^ 2 - |tau| ^ 2 := by ring
        _ = B_tau ^ 2 - tau ^ 2 := by rw [sq_abs]
    have hprod : 0 ≤ (B_tau - |tau|) * (B_tau + |tau|) := by
      exact mul_nonneg (sub_nonneg.mpr hB) (add_nonneg hB0 (abs_nonneg tau))
    rw [hfac] at hprod
    linarith
  have hcoef : 0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) := by
    exact div_nonneg hD.le (by nlinarith [sq_nonneg sig_pi])
  have hterm1 : 0 ≤ ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
      * (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 := by
    exact mul_nonneg hcoef (sq_nonneg _)
  have hterm2 : 0 ≤ (B_tau ^ 2 - tau ^ 2) / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    exact div_nonneg (by linarith) (by nlinarith [hD])
  have hnonneg : 0 ≤ ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
          * (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
         + (B_tau ^ 2 - tau ^ 2) / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) :=
    add_nonneg hterm1 hterm2
  have hgap : 0 ≤ logconst + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
        - (logconst + (1 / 2) * xi ^ 2 - (sig_mu * xi + tau) ^ 2 / (2 * sig_pi ^ 2)) := by
    rw [h2]
    exact hnonneg
  linarith

end V0025Cert
