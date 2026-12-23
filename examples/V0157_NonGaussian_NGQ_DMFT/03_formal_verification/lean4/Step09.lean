import DMFTFoundations

noncomputable section

namespace V0157Cert
open DMFTFoundations

def Step09_rho_can (tau xi : ℝ) : ℝ :=
  (5 / 4 : ℝ) * Real.exp (-(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
    + (25 / 18 : ℝ) * tau ^ 2)

theorem v0157_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (tau xi B_tau : ℝ)
    (hsum : sumN Q wq = 1)
    (hrho : ∀ q, q < Q → rho_q q = Step09_rho_can tau (-((25 / 9 : ℝ) * tau)))
    (htau : |tau| ≤ B_tau) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧
    (Step09_rho_can tau (-((25 / 9 : ℝ) * tau)) ≤
        (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2))
    ∧
    (sumN Q (fun q => wq q * rho_q q) ≤
        (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2)) := by
  have hcomp : (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 := by
    ring
  have hτbounds := abs_le.mp htau
  have hb1 : 0 ≤ B_tau - tau := by linarith [hτbounds.2]
  have hb2 : 0 ≤ B_tau + tau := by linarith [hτbounds.1]
  have hprod : 0 ≤ (B_tau - tau) * (B_tau + tau) := mul_nonneg hb1 hb2
  have htau_sq : tau ^ 2 ≤ B_tau ^ 2 := by nlinarith [hprod]
  have hExpm : (25 / 18 : ℝ) * tau ^ 2 ≤ (25 / 18 : ℝ) * B_tau ^ 2 :=
    mul_le_mul_of_nonneg_left htau_sq (by norm_num)
  have hExp : Real.exp ((25 / 18 : ℝ) * tau ^ 2) ≤
      Real.exp ((25 / 18 : ℝ) * B_tau ^ 2) := Real.exp_le_exp.mpr hExpm
  have hbase : (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * tau ^ 2) ≤
      (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2) :=
    mul_le_mul_of_nonneg_left hExp (by norm_num)
  have hxi : -((25 / 9 : ℝ) * tau) + (25 / 9 : ℝ) * tau = 0 := by ring
  have hrho_bound : Step09_rho_can tau (-((25 / 9 : ℝ) * tau)) ≤
      (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2) := by
    simpa [Step09_rho_can, hxi] using hbase
  have hcongr : sumN Q (fun q => wq q * rho_q q) =
      sumN Q (fun q => wq q * Step09_rho_can tau (-((25 / 9 : ℝ) * tau))) := by
    apply sumN_ext
    intro i hi
    rw [hrho i hi]
  have hsum_const :
      sumN Q (fun q => wq q * Step09_rho_can tau (-((25 / 9 : ℝ) * tau))) =
      Step09_rho_can tau (-((25 / 9 : ℝ) * tau)) := by
    rw [sumN_scale_r Q (Step09_rho_can tau (-((25 / 9 : ℝ) * tau))) wq, hsum]
    ring
  have hweighted_eq : sumN Q (fun q => wq q * rho_q q) =
      Step09_rho_can tau (-((25 / 9 : ℝ) * tau)) := by
    rw [hcongr, hsum_const]
  refine ⟨hcomp, hrho_bound, ?_⟩
  rw [hweighted_eq]
  exact hrho_bound

end V0157Cert
