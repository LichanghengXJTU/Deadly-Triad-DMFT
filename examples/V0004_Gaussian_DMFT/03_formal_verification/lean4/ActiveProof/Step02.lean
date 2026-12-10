import DMFTFoundations

noncomputable section

namespace V0004Cert

open DMFTFoundations

theorem v0004_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ)
    (gamma rho Delta R_res sig_pi eta_w eta_pi eta_f eta_n : ℝ)
    (w w_R : Vec)
    (phi : ℕ → Vec)
    (psi_s psi_sp i_sp f_s f_sp k_a : ℝ)
    (s s_next : ℕ)
    (hB : Real.sqrt (B : ℝ) ≠ 0)
    (hN : Real.sqrt (N : ℝ) ≠ 0)
    (hM : Real.sqrt (M : ℝ) ≠ 0)
    (hk_a : k_a = f_s)
    (hf_s : f_s = 1 + eta_n * psi_s / Real.sqrt (M : ℝ))
    (hf_sp : f_sp = 1 + eta_n * psi_sp / Real.sqrt (M : ℝ)) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) =
      eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (Real.sqrt (B : ℝ) * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) =
      eta_f / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (i_sp + gamma * rho * f_s - f_sp =
      (i_sp - f_sp) + gamma * rho * f_s) ∧
    (i_sp + gamma * rho * f_s - f_sp =
      i_sp - 1 + gamma * rho +
        (gamma * rho * eta_n * psi_s - eta_n * psi_sp) / Real.sqrt (M : ℝ)) ∧
    (k_a * rho * Delta * R_res * psi_sp / sig_pi ^ 2 =
      (1 + eta_n * psi_s / Real.sqrt (M : ℝ)) *
        rho * Delta * R_res * psi_sp / sig_pi ^ 2) := by
  have hscale : ∀ (eta : ℝ) (D : ℕ), Real.sqrt (D : ℝ) ≠ 0 →
      Real.sqrt (B : ℝ) * (eta / ((B : ℝ) * Real.sqrt (D : ℝ))) =
        eta / (Real.sqrt (B : ℝ) * Real.sqrt (D : ℝ)) := by
    intro eta D hD
    have hBsq : (Real.sqrt (B : ℝ)) ^ 2 = (B : ℝ) := Real.sq_sqrt (by positivity)
    have hBsq' : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) := by
      rw [← pow_two]
      exact hBsq
    have hB0 : (B : ℝ) ≠ 0 := by
      rw [← hBsq]
      exact pow_ne_zero 2 hB
    have hden1 : (B : ℝ) * Real.sqrt (D : ℝ) ≠ 0 := mul_ne_zero hB0 hD
    have hden2 : Real.sqrt (B : ℝ) * Real.sqrt (D : ℝ) ≠ 0 := mul_ne_zero hB hD
    calc
      Real.sqrt (B : ℝ) * (eta / ((B : ℝ) * Real.sqrt (D : ℝ)))
          = (Real.sqrt (B : ℝ) * eta) / ((B : ℝ) * Real.sqrt (D : ℝ)) := by
              rw [mul_div_assoc]
      _ = eta / (Real.sqrt (B : ℝ) * Real.sqrt (D : ℝ)) := by
            rw [div_eq_div_iff hden1 hden2]
            calc
              (Real.sqrt (B : ℝ) * eta) * (Real.sqrt (B : ℝ) * Real.sqrt (D : ℝ))
                  = eta * ((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
                      Real.sqrt (D : ℝ)) := by ring
              _ = eta * ((B : ℝ) * Real.sqrt (D : ℝ)) := by rw [hBsq']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact hscale eta_w N hN
  · exact hscale eta_pi M hM
  · exact hscale eta_f M hM
  · ring
  · rw [hf_s, hf_sp]
    field_simp [hM]
    ring
  · rw [hk_a, hf_s]

end V0004Cert

end
