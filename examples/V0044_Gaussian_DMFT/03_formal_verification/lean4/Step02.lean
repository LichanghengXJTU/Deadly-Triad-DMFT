import DMFTFoundations

noncomputable section

namespace V0044Cert

open DMFTFoundations

theorem v0044_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ) (gamma sig_pi sig_mu eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act : ℝ)
    (Fw Fpi : ℕ → ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hsB : Real.sqrt (B : ℝ) ≠ 0)
    (hsM : Real.sqrt (M : ℝ) ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ (force_pi sig_pi rho Delta R_act = rho * Delta * R_act * (1 / (sig_pi ^ 2)))
    ∧ ((eta_w / ((B : ℝ) * Real.sqrt (B : ℝ))) * sumN B Fw =
       (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (B : ℝ)))) *
         ((Real.sqrt (B : ℝ))⁻¹ * sumN B Fw))
    ∧ ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B Fpi =
       (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
         ((Real.sqrt (B : ℝ))⁻¹ * sumN B Fpi)) := by
  have hBmulB : (B : ℝ) * Real.sqrt (B : ℝ) ≠ 0 := mul_ne_zero hB hsB
  have hBmulM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hsM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · simp only [force_pi, div_eq_mul_inv] <;> ring
  · field_simp [hBmulB, hsB] <;> ring
  · field_simp [hBmulM, hsB] <;> ring

end V0044Cert
