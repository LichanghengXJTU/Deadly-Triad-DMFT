import DMFTFoundations

namespace V0230Cert
open DMFTFoundations

theorem Step09_square (xi tau : ℝ) :
    xi^2/2 - (25/32)*(xi+tau)^2 =
      -(9/32)*(xi+(25/9)*tau)^2 + (25/18)*tau^2 := by ring

theorem Step09_action_mass :
  (∀ sp sm t r x : ℝ, 0 < sp → 0 < sm → 0 < r → r^2 = 2*sm^2-sp^2 →
    ((sm/sp)^2) * Real.exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * Real.exp (t^2/r^2)) * ((r/sp) * Real.exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) ∧
  (∀ sp sm t x : ℝ, 0 < sp → 0 < sm → 2*sm^2-sp^2 ≤ 0 →
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 ∧ 0 ≤ (sp^2-2*sm^2)/(2*sp^2)) := by
  constructor
  · intro sp sm t r x hp hm hr he
    have hx : x^2/2 - (t+sm*x)^2/sp^2 = t^2/r^2 + (-(((r/sp)*(x+2*sm*t/r^2))^2))/2 := by
      field_simp
      ring_nf
      simp only [show r^4 = (r^2)^2 by ring, show r^6 = (r^2)^3 by ring,
        show r^8 = (r^2)^4 by ring, he]
      ring
    have hk : (sm/sp)^2 = (sm^2/(sp*r)) * (r/sp) := by field_simp <;> ring
    rw [hx, Real.exp_add, hk]
    ring
  · intro sp sm t x hp hm h
    constructor
    · field_simp
      ring
    · exact div_nonneg (by linarith) (by positivity)

set_option maxHeartbeats 1200000 in
theorem v0230_ngq_step09_compact_measure_pole_elimination :
  ((∀ sp sm t r x : ℝ, 0 < sp → 0 < sm → 0 < r → r^2 = 2*sm^2-sp^2 →
    ((sm/sp)^2) * Real.exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * Real.exp (t^2/r^2)) * ((r/sp) * Real.exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) ∧
  (∀ sp sm t x : ℝ, 0 < sp → 0 < sm → 2*sm^2-sp^2 ≤ 0 →
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 ∧ 0 ≤ (sp^2-2*sm^2)/(2*sp^2))) ∧
  (∀ xi tau : ℝ,
    rho_from_densities 0 tau (4/5) 1 (tau+xi) =
      (5/4)*Real.exp (xi^2/2 - (25/32)*(xi+tau)^2)) ∧
  (∀ xi tau : ℝ,
    xi^2/2 - (25/32)*(xi+tau)^2 =
      -(9/32)*(xi+(25/9)*tau)^2 + (25/18)*tau^2) ∧
  (∀ (Q : ℕ) (wq xi tau : ℕ → ℝ) (Btau : ℝ),
    sumN Q wq = 1 →
    (∀ q, q < Q → 0 ≤ wq q) →
    (∀ q, q < Q → |tau q| ≤ Btau) →
    sumN Q (fun q => wq q * ((5/4)*Real.exp ((xi q)^2/2 - (25/32)*(xi q+tau q)^2))) ≤
      (5/4)*Real.exp ((25/18)*Btau^2)) ∧
  (∀ sp sm tau xi : ℝ, 0 < sp → 0 < sm → 0 < sm^2-sp^2 →
    xi^2/2 - (tau+sm*xi)^2/(2*sp^2) =
      -((sm^2-sp^2)/(2*sp^2))*(xi+sm*tau/(sm^2-sp^2))^2 + tau^2/(2*(sm^2-sp^2))) ∧
  (∀ sp sm tau xi : ℝ, 0 < sp → 0 < sm → 0 < 2*sm^2-sp^2 →
    2*(xi^2/2 - (tau+sm*xi)^2/(2*sp^2)) - xi^2/2 =
      -((2*sm^2-sp^2)/(2*sp^2))*(xi+2*sm*tau/(2*sm^2-sp^2))^2 + tau^2/(2*sm^2-sp^2)) ∧
  (∀ sp sm tau xi : ℝ, 0 < sp → 0 < sm → 2*sm^2-sp^2 ≤ 0 →
    2*(xi^2/2 - (tau+sm*xi)^2/(2*sp^2)) - xi^2/2 =
      (-(2*sm^2-sp^2)/(2*sp^2))*xi^2 - 2*sm*tau*xi/sp^2 - tau^2/sp^2 ∧
    0 ≤ -(2*sm^2-sp^2)/(2*sp^2)) := by
  refine ⟨Step09_action_mass, ?_⟩
  refine ⟨?_, Step09_square, ?_, ?_, ?_, ?_⟩
  · intro xi tau
    have H := (eq02_v0001_gaussian_importance_ratio 0 tau (4/5) 1 xi
      (by norm_num) (by norm_num)).1
    simp only [one_mul, sub_zero] at H
    rw [H, rho_compact_R]
    congr 1
    · norm_num
    · congr 1
      ring
  · intro Q wq xi tau Btau hsum hw htau
    let C := (5/4)*Real.exp ((25/18)*Btau^2)
    have H : 0 ≤ sumN Q (fun q => wq q * C -
        wq q * ((5/4)*Real.exp ((xi q)^2/2 - (25/32)*(xi q+tau q)^2))) := by
      apply sumN_nonneg
      intro q hq
      apply sub_nonneg.mpr
      apply mul_le_mul_of_nonneg_left _ (hw q hq)
      unfold C
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      rw [Step09_square]
      obtain ⟨ha, hb⟩ := abs_le.mp (htau q hq)
      have hs : (tau q)^2 ≤ Btau^2 := by nlinarith
      nlinarith [sq_nonneg (xi q + (25/9)*tau q)]
    rw [sumN_minus, sumN_scale_r, hsum, one_mul] at H
    exact sub_nonneg.mp H
  · intro sp sm tau xi hsp _ hd
    field_simp [ne_of_gt hd]
    ring
  · intro sp sm tau xi hsp _ hh
    field_simp [ne_of_gt hh]
    ring
  · intro sp sm tau xi hsp _ hh
    constructor
    · field_simp
      ring
    · exact div_nonneg (neg_nonneg.mpr hh) (by positivity)

end V0230Cert
