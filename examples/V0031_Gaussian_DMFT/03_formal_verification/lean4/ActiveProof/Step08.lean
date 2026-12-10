import DMFTFoundations

noncomputable section

namespace V0031Cert

open DMFTFoundations

structure step08_Sector4 where
  w : Vec
  tpi : Vec
  tmu : Vec
  eta : Vec

def step08_dot4 (N M : ℕ) (X Y : step08_Sector4) : ℝ :=
  dot N X.w Y.w + dot M X.tpi Y.tpi + dot M X.tmu Y.tmu + dot M X.eta Y.eta

def step08_sub4 (X Y : step08_Sector4) : step08_Sector4 :=
  { w := fun j => X.w j - Y.w j
    tpi := fun j => X.tpi j - Y.tpi j
    tmu := fun j => X.tmu j - Y.tmu j
    eta := fun j => X.eta j - Y.eta j }

def step08_add4 (X Y : step08_Sector4) : step08_Sector4 :=
  { w := fun j => X.w j + Y.w j
    tpi := fun j => X.tpi j + Y.tpi j
    tmu := fun j => X.tmu j + Y.tmu j
    eta := fun j => X.eta j + Y.eta j }

theorem v0031_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M : ℕ)
    (Xn Xnext Xhat Drift xi_step : step08_Sector4) :
    ((Hdd * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      Hdt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = uD) ∧
     (Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      Htt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = utau) ∧
     (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (step08_dot4 N M Xhat (step08_sub4 Xnext Xn) - step08_dot4 N M Xhat Drift - step08_dot4 N M Xhat xi_step =
      step08_dot4 N M Xhat (step08_sub4 Xnext (step08_add4 (step08_add4 Xn Drift) xi_step))) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · field_simp [hdet]
      ring
    · field_simp [hdet]
      ring
    · have hdet2 : 2 * (Hdd * Htt - Hdt ^ 2) ≠ 0 := by
        exact mul_ne_zero (by norm_num) hdet
      field_simp [hdet, hdet2]
      ring
  · have dot_sub_r : ∀ (n : ℕ) (u v w : Vec),
        dot n u (fun j => v j - w j) = dot n u v - dot n u w := by
      intro n u v w
      unfold dot
      calc
        sumN n (fun j => u j * (v j - w j))
            = sumN n (fun j => u j * v j - u j * w j) := by
          apply sumN_ext
          intro i hi
          ring
        _ = sumN n (fun j => u j * v j) - sumN n (fun j => u j * w j) := by
          rw [sumN_minus]
    have dot_add_r : ∀ (n : ℕ) (u v w : Vec),
        dot n u (fun j => v j + w j) = dot n u v + dot n u w := by
      intro n u v w
      unfold dot
      calc
        sumN n (fun j => u j * (v j + w j))
            = sumN n (fun j => u j * v j + u j * w j) := by
          apply sumN_ext
          intro i hi
          ring
        _ = sumN n (fun j => u j * v j) + sumN n (fun j => u j * w j) := by
          rw [sumN_plus]
    unfold step08_dot4 step08_sub4 step08_add4
    simp only [dot_sub_r, dot_add_r]
    ring

end V0031Cert
