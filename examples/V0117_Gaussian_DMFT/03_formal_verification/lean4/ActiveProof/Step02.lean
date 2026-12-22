import DMFTFoundations

noncomputable section

namespace V0117Cert

open DMFTFoundations

theorem v0117_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_f k0 rho Delta R_act : ℝ)
    (f_eta_s f_eta_sp i_sp : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R : Vec)
    (s s_next j : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun k => w_R k - w k) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * k0 * rho * Delta * (phi s j) =
      ((eta_w * k0 * rho * Delta * (phi s j)) /
        ((B : ℝ) * Real.sqrt (N : ℝ)))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * f_eta_s *
        force_pi sig_pi rho Delta R_act * (psi s j) =
      ((eta_pi * f_eta_s * rho * Delta * R_act * (psi s j)) /
        ((B : ℝ) * Real.sqrt (M : ℝ))) / sig_pi ^ 2) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_sp + gamma * rho * f_eta_s - f_eta_sp) * (psi s_next j) =
      ((eta_f * (i_sp + gamma * rho * f_eta_s - f_eta_sp) * (psi s_next j)) /
        ((B : ℝ) * Real.sqrt (M : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · simp only [div_eq_mul_inv]
    ring
  · unfold force_pi
    simp only [div_eq_mul_inv]
    ring
  · simp only [div_eq_mul_inv]
    ring

end V0117Cert

end
