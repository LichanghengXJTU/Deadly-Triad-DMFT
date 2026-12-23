import DMFTFoundations

noncomputable section

namespace V0221Cert

open DMFTFoundations

theorem v0221_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma etaw etap sig_pi rho Delta R_act k_a : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval t1
      (fun x => dirac_eval (t2 x)
        (fun y => dirac_eval (t3 x y) (fun z => G x y z)))
      = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ (Real.sqrt (B : ℝ) * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      etaw / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)))
    ∧ (Real.sqrt (B : ℝ) * (etap / ((B : ℝ) * Real.sqrt (M : ℝ))) =
      etap / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)))
    ∧ (k_a * rho * Delta * R_act / sig_pi ^ 2 =
      k_a * force_pi sig_pi rho Delta R_act) := by
  have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hB_sq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt hB_nonneg
  have hN_sq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt hN_nonneg
  have hM_sq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
    Real.mul_self_sqrt hM_nonneg
  have hB_real_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hB_sqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := by
    intro hz
    have hBz : (B : ℝ) = 0 := by
      calc
        (B : ℝ) = Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) := hB_sq.symm
        _ = 0 := by rw [hz, zero_mul]
    exact (ne_of_gt hB_real_pos) hBz
  have hN_sqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := by
    intro hz
    have hNz : (N : ℝ) = 0 := by
      calc
        (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := hN_sq.symm
        _ = 0 := by rw [hz, zero_mul]
    exact (ne_of_gt hN_real_pos) hNz
  have hM_sqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := by
    intro hz
    have hMz : (M : ℝ) = 0 := by
      calc
        (M : ℝ) = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := hM_sq.symm
        _ = 0 := by rw [hz, zero_mul]
    exact (ne_of_gt hM_real_pos) hMz
  have hBN_ne : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hB_sqrt_ne hN_sqrt_ne
  have hBM_ne : Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hB_sqrt_ne hM_sqrt_ne
  have hBBN_ne :
      Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
    mul_ne_zero hB_sqrt_ne hBN_ne
  have hBBM_ne :
      Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 :=
    mul_ne_zero hB_sqrt_ne hBM_ne
  have hBdenN :
      (B : ℝ) * Real.sqrt (N : ℝ) =
        Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
    rw [← mul_assoc, hB_sq]
  have hBdenM :
      (B : ℝ) * Real.sqrt (M : ℝ) =
        Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) := by
    rw [← mul_assoc, hB_sq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1
          (fun x => dirac_eval (t2 x)
            (fun y => dirac_eval (t3 x y) (fun z => G x y z)))
          = dirac_eval (t3 t1 (t2 t1)) (fun z => G t1 (t2 t1) z) := by
              exact eq06_dirac_embedding_elimination t1 t2
                (fun x y => dirac_eval (t3 x y) (fun z => G x y z))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [hBdenN]
    field_simp [hB_sqrt_ne, hN_sqrt_ne, hBN_ne, hBBN_ne]
    ring
  · rw [hBdenM]
    field_simp [hB_sqrt_ne, hM_sqrt_ne, hBM_ne, hBBM_ne]
    ring
  · rw [show k_a * rho * Delta * R_act = k_a * (rho * Delta * R_act) by ring]
    rw [mul_div_assoc]
    rw [force_pi]

end V0221Cert
