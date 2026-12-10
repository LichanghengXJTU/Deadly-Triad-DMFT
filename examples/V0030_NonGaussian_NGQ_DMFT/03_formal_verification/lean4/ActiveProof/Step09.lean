import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step09_compact_measure_pole_elimination
    (sig_pi sig_mu tau xi B_tau : ℝ)
    (hpi : 0 < sig_pi) (hmu : 0 < sig_mu)
    (hDelta : 0 < sig_mu ^ 2 - sig_pi ^ 2)
    (hB : 0 ≤ B_tau) (htau : |tau| ≤ B_tau) :
    ((1 / 2 : ℝ) * xi ^ 2 -
        (sig_mu ^ 2 / (2 * sig_pi ^ 2)) * (xi + tau / sig_mu) ^ 2 =
      -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    (Real.log (sig_mu / sig_pi) +
        ((1 / 2 : ℝ) * xi ^ 2 -
          (sig_mu ^ 2 / (2 * sig_pi ^ 2)) * (xi + tau / sig_mu) ^ 2) ≤
      Real.log (sig_mu / sig_pi) +
        B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2) := by
  have hpi' : sig_pi ≠ 0 := ne_of_gt hpi
  have hmu' : sig_mu ≠ 0 := ne_of_gt hmu
  have hD : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hDelta
  have hpi2pos : 0 < sig_pi ^ 2 := sq_pos_of_pos hpi
  have hmu2pos : 0 < sig_mu ^ 2 := sq_pos_of_pos hmu
  have hdenpos : 0 < 2 * sig_pi ^ 2 := by linarith
  have h2Dpos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2) := by linarith
  have htau2 : tau ^ 2 ≤ B_tau ^ 2 := by
    have hhigh : tau ≤ B_tau := (abs_le.mp htau).2
    have hlow : -B_tau ≤ tau := (abs_le.mp htau).1
    have h1 : 0 ≤ B_tau - tau := by linarith
    have h2 : 0 ≤ B_tau + tau := by linarith
    have h3 : 0 ≤ (B_tau - tau) * (B_tau + tau) := mul_nonneg h1 h2
    nlinarith [h3]
  have hmain :
      (1 / 2 : ℝ) * xi ^ 2 -
          (sig_mu ^ 2 / (2 * sig_pi ^ 2)) * (xi + tau / sig_mu) ^ 2 =
        -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 +
          tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    have hpi2 : sig_pi ^ 2 ≠ 0 := ne_of_gt hpi2pos
    have hmu2 : sig_mu ^ 2 ≠ 0 := ne_of_gt hmu2pos
    have h2D : 2 * (sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 := ne_of_gt h2Dpos
    have h2pi2 : 2 * sig_pi ^ 2 ≠ 0 := ne_of_gt hdenpos
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    field_simp [hpi', hmu', hpi2, hmu2, hD, h2D, h2pi2, h2ne]
    ring
  constructor
  · exact hmain
  constructor
  · rw [hmain]
    have hsquare_nonneg :
        0 ≤ (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
      sq_nonneg _
    have hcoef_nonneg :
        0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) :=
      div_nonneg (le_of_lt hDelta) (le_of_lt hdenpos)
    have hleft_nonpos :
        -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 ≤ 0 := by
      have hmul :
          0 ≤ ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
              (xi + sig_mu * tau / (sig_mu ^ 2 - sig_pi ^ 2)) ^ 2 :=
        mul_nonneg hcoef_nonneg hsquare_nonneg
      nlinarith [hmul]
    have htau2div :
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) ≤
          B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) :=
      div_le_div_of_nonneg_right htau2 (le_of_lt h2Dpos)
    linarith [hleft_nonpos, htau2div]
  · ring

end V0030Cert

end
