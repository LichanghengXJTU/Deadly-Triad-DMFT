import DMFTFoundations

noncomputable section

namespace V0074Cert

open DMFTFoundations

theorem v0074_step02_dirac_embedding_and_td_decomp
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ)
    (gamma sig_pi rho Delta R_act etaw etapi etaf : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (i_eta f_eta f_eta_next : ℝ)
    (i_b f_b f_b_next : ℕ → ℝ)
    (sB : ℝ) (hB : sB ≠ 0)
    (hN : Real.sqrt (N : ℝ) ≠ 0)
    (hM : Real.sqrt (M : ℝ) ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act
      = (1 / sig_pi ^ 2) * (rho * Delta * R_act)) ∧
    (i_eta + gamma * rho * f_eta - f_eta_next
      = i_eta - f_eta_next + gamma * rho * f_eta) ∧
    (sumN B (fun b => i_b b + gamma * rho * f_b b - f_b_next b)
      = sumN B (fun b => i_b b - f_b_next b + gamma * rho * f_b b)) ∧
    ((etaw / ((sB ^ 2) * Real.sqrt (N : ℝ))) * sB
      = etaw / (sB * Real.sqrt (N : ℝ))) ∧
    ((etapi / ((sB ^ 2) * Real.sqrt (M : ℝ))) * (sB ^ 2)
      = etapi / Real.sqrt (M : ℝ)) ∧
    ((etaf / ((sB ^ 2) * Real.sqrt (M : ℝ))) * (sB ^ 2)
      = etaf / Real.sqrt (M : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · simp only [force_pi, div_eq_mul_inv, one_mul]
    ring
  · ring
  · apply sumN_ext
    intro b hb
    ring
  · have hB2N : sB ^ 2 ≠ 0 := pow_ne_zero 2 hB
    have hdenN1 : (sB ^ 2) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB2N hN
    have hdenN2 : sB * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hN
    field_simp [hdenN1, hdenN2, hB, hB2N, hN] <;> ring
  · have hB2M : sB ^ 2 ≠ 0 := pow_ne_zero 2 hB
    have hdenM : (sB ^ 2) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB2M hM
    field_simp [hdenM, hB, hB2M, hM] <;> ring
  · have hB2M' : sB ^ 2 ≠ 0 := pow_ne_zero 2 hB
    have hdenM' : (sB ^ 2) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB2M' hM
    field_simp [hdenM', hB, hB2M', hM] <;> ring

end V0074Cert

end
