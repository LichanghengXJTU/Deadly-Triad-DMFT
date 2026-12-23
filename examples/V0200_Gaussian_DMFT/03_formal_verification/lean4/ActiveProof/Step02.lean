import DMFTFoundations

noncomputable section

namespace V0200Cert

open DMFTFoundations

theorem v0200_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (gamma eta_w eta_pi sig_pi rho Delta R_act : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (hBpos : (0 : ℝ) < (B : ℝ))
    (hNpos : (0 : ℝ) < (N : ℝ))
    (hMpos : (0 : ℝ) < (M : ℝ)) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
      dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * (R_act / (sig_pi ^ 2))) ∧
    ((Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ^ 2 *
        (B : ℝ) * (N : ℝ) = eta_w ^ 2) ∧
    (((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) ^ 2) *
        (B : ℝ) ^ 2 * (M : ℝ) = eta_pi ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold dirac_eval; rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  · have hB0 : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hBpos
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
    have hBsq : (Real.sqrt (B : ℝ)) ^ 2 = (B : ℝ) := Real.sq_sqrt hB0
    have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    calc
      (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ^ 2 *
          (B : ℝ) * (N : ℝ)
          = (Real.sqrt (B : ℝ)) ^ 2 * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) ^ 2 *
              (B : ℝ) * (N : ℝ) := by rw [mul_pow]
      _ = (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) ^ 2 *
              (B : ℝ) * (N : ℝ) := by rw [hBsq]
      _ = (B : ℝ) * (eta_w ^ 2 / ((B : ℝ) * Real.sqrt (N : ℝ)) ^ 2) *
              (B : ℝ) * (N : ℝ) := by rw [div_pow]
      _ = (B : ℝ) * (eta_w ^ 2 / ((B : ℝ) ^ 2 * (Real.sqrt (N : ℝ)) ^ 2)) *
              (B : ℝ) * (N : ℝ) := by rw [mul_pow]
      _ = (B : ℝ) * (eta_w ^ 2 / ((B : ℝ) ^ 2 * (N : ℝ))) *
              (B : ℝ) * (N : ℝ) := by rw [hNsq]
      _ = eta_w ^ 2 := by
          have hBN2ne : ((B : ℝ) ^ 2 * (N : ℝ)) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 hBne) hNne
          field_simp [hBN2ne]; ring
  · have hM0 : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMpos
    have hMsq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hM0
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    calc
      ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) ^ 2) *
          (B : ℝ) ^ 2 * (M : ℝ)
          = (eta_pi ^ 2 / ((B : ℝ) * Real.sqrt (M : ℝ)) ^ 2) *
              (B : ℝ) ^ 2 * (M : ℝ) := by rw [div_pow]
      _ = (eta_pi ^ 2 / ((B : ℝ) ^ 2 * (Real.sqrt (M : ℝ)) ^ 2)) *
              (B : ℝ) ^ 2 * (M : ℝ) := by rw [mul_pow]
      _ = (eta_pi ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ))) *
              (B : ℝ) ^ 2 * (M : ℝ) := by rw [hMsq]
      _ = eta_pi ^ 2 := by
          have hBM2ne : ((B : ℝ) ^ 2 * (M : ℝ)) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 hBne) hMne
          field_simp [hBM2ne]; ring

end V0200Cert
