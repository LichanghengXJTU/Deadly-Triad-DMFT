import DMFTFoundations

noncomputable section
namespace V0020Cert
open DMFTFoundations

theorem v0020_ngq_step09_compact_measure_pole_elimination
    (sig_pi sig_mu tau xi B : ℝ)
    (hpi : 0 < sig_pi) (hmu : sig_pi < sig_mu) (hB : |tau| ≤ B) :
    (Real.log (sig_mu / sig_pi) - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2
      = Real.log (sig_mu / sig_pi)
          - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
              * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧ (Real.log (sig_mu / sig_pi) - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2
          ≤ Real.log (sig_mu / sig_pi) + B ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧ (Real.log (5 / 4) - (tau + xi) ^ 2 / (2 * ((4 : ℝ) / 5) ^ 2) + xi ^ 2 / 2
          = Real.log (5 / 4) - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2)
    ∧ (Real.log (5 / 4) - (tau + xi) ^ 2 / (2 * ((4 : ℝ) / 5) ^ 2) + xi ^ 2 / 2
          ≤ Real.log (5 / 4) + (25 / 18) * B ^ 2) := by
  have hmu_pos : 0 < sig_mu := lt_trans hpi hmu
  have hsq : sig_pi ^ 2 < sig_mu ^ 2 := by
    have hdiff : 0 < sig_mu - sig_pi := sub_pos.mpr hmu
    have hsum : 0 < sig_mu + sig_pi := add_pos hmu_pos hpi
    have hprod : 0 < (sig_mu - sig_pi) * (sig_mu + sig_pi) := mul_pos hdiff hsum
    nlinarith [hprod]
  have hDelta_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2 := by linarith [hsq]
  have hDelta_ne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hDelta_pos
  have hpi_ne : sig_pi ≠ 0 := ne_of_gt hpi
  have hpi_sq_pos : 0 < sig_pi ^ 2 := pow_pos hpi 2
  have hden_sigma_pos : 0 < 2 * sig_pi ^ 2 := by nlinarith [hpi_sq_pos]
  have hden_delta_pos : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2) := by nlinarith [hDelta_pos]
  have htau_sq : tau ^ 2 ≤ B ^ 2 := by
    have hBnonneg : 0 ≤ B := le_trans (abs_nonneg tau) hB
    have hlow : -B ≤ tau := (abs_le.mp hB).1
    have hhigh : tau ≤ B := (abs_le.mp hB).2
    have h1 : 0 ≤ B - tau := sub_nonneg.mpr hhigh
    have h2 : 0 ≤ B + tau := by linarith
    have hprod : 0 ≤ (B - tau) * (B + tau) := mul_nonneg h1 h2
    nlinarith [hprod]
  have hcomplete :
      Real.log (sig_mu / sig_pi) - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2
        = Real.log (sig_mu / sig_pi)
            - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
                * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
            + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    have hAlg :
        - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2
          = - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
              * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
            + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
      have hpi2_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi.ne'
      have htwo_pi2_ne : 2 * sig_pi ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) hpi2_ne
      have htwo_delta_ne : 2 * (sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 :=
        mul_ne_zero (by norm_num) hDelta_ne
      field_simp [hDelta_ne, hpi2_ne, hpi.ne', htwo_pi2_ne, htwo_delta_ne]
      ring
    have hlog := congrArg
      (fun t : ℝ => Real.log (sig_mu / sig_pi) + t) hAlg
    calc
      Real.log (sig_mu / sig_pi) - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2
          = Real.log (sig_mu / sig_pi)
              + (- (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2) := by ring
      _ = Real.log (sig_mu / sig_pi)
              + (- ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
                  * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
                + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := hlog
      _ = Real.log (sig_mu / sig_pi)
              - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
                  * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
              + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by ring
  have hgen_bound :
      Real.log (sig_mu / sig_pi) - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2
        ≤ Real.log (sig_mu / sig_pi) + B ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    have hsquare :
        0 ≤ (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 := sq_nonneg _
    have hcoef_nonneg :
        0 ≤ (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2) :=
      div_nonneg (le_of_lt hDelta_pos) (le_of_lt hden_sigma_pos)
    have hneg :
        - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
            * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 ≤ 0 := by
      have hmul :
          0 ≤ ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
              * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 :=
        mul_nonneg hcoef_nonneg hsquare
      nlinarith [hmul]
    have hfrac :
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
          ≤ B ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) :=
      div_le_div_of_nonneg_right htau_sq (le_of_lt hden_delta_pos)
    have hmain :
        - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
            * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
          ≤ B ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
      linarith [hneg, hfrac]
    calc
      Real.log (sig_mu / sig_pi) - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2
          = Real.log (sig_mu / sig_pi)
              - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
                  * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
              + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := hcomplete
      _ ≤ Real.log (sig_mu / sig_pi) + B ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
        linarith [hmain]
  have hcanon_eq :
      Real.log (5 / 4) - (tau + xi) ^ 2 / (2 * ((4 : ℝ) / 5) ^ 2) + xi ^ 2 / 2
        = Real.log (5 / 4) - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2 := by
    ring_nf
  have hcanon_bound :
      Real.log (5 / 4) - (tau + xi) ^ 2 / (2 * ((4 : ℝ) / 5) ^ 2) + xi ^ 2 / 2
        ≤ Real.log (5 / 4) + (25 / 18) * B ^ 2 := by
    have hnegC :
        - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 ≤ 0 := by
      have hcoef : (0 : ℝ) ≤ 9 / 32 := by norm_num
      have hmul :
          0 ≤ (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 :=
        mul_nonneg hcoef (sq_nonneg _)
      nlinarith [hmul]
    have htauC :
        (25 / 18 : ℝ) * tau ^ 2 ≤ (25 / 18 : ℝ) * B ^ 2 := by
      nlinarith [htau_sq]
    have hmainC :
        - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 ≤ (25 / 18 : ℝ) * B ^ 2 := by
      linarith [hnegC, htauC]
    calc
      Real.log (5 / 4) - (tau + xi) ^ 2 / (2 * ((4 : ℝ) / 5) ^ 2) + xi ^ 2 / 2
          = Real.log (5 / 4) - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
              + (25 / 18) * tau ^ 2 := hcanon_eq
      _ ≤ Real.log (5 / 4) + (25 / 18) * B ^ 2 := by
        linarith [hmainC]
  constructor
  · exact hcomplete
  constructor
  · exact hgen_bound
  constructor
  · exact hcanon_eq
  · exact hcanon_bound

end V0020Cert
