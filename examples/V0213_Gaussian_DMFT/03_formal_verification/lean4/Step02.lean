import DMFTFoundations

noncomputable section

namespace V0213Cert

open DMFTFoundations

theorem v0213_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi gamma eta_pi eta_f rho Delta_val k_a k_c i_n R_act X : ℝ)
    (w w_R eta_vec : Vec)
    (phi psi : ℕ → Vec)
    (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hM : Real.sqrt (M : ℝ) ≠ 0)
    : dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => H y1 y2 y3)))
        = H t1 (t2 t1) (t3 t1 (t2 t1))
      ∧ proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))
      ∧ force_pi sig_pi rho Delta_val R_act
        = rho * Delta_val * (R_act / sig_pi ^ 2)
      ∧ (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            ((B : ℝ) * (k_a * force_pi sig_pi rho Delta_val R_act))
          = (eta_pi / Real.sqrt (M : ℝ)) *
            (k_a * force_pi sig_pi rho Delta_val R_act)
      ∧ i_n + gamma * rho * (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M eta_vec (psi s))
            - (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M eta_vec (psi s_next))
          = (i_n + gamma * rho - 1) +
            (Real.sqrt (M : ℝ))⁻¹ *
              (gamma * rho * dot M eta_vec (psi s) - dot M eta_vec (psi s_next))
      ∧ (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * ((B : ℝ) * X)
          = (eta_f / Real.sqrt (M : ℝ)) * X := by
  have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => H y1 y2 y3))]
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    ring
  · field_simp [hB, hM]
    ring
  · ring
  · field_simp [hB, hM]
    ring

end V0213Cert
