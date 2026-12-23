import DMFTFoundations

noncomputable section

namespace V0183Cert

open DMFTFoundations

def step02_f_eta (M : ℕ) (eta : Vec) (psi : ℕ → Vec) (s : ℕ) : ℝ :=
  1 + dot M eta (psi s) / Real.sqrt (M : ℝ)

theorem v0183_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma sig_pi rho Delta R_act eta_pi eta_mu : ℝ)
    (phi psi : ℕ → Vec) (w w_R eta theta_pi theta_mu z : Vec)
    (s s_next : ℕ) (i_next : ℝ)
    (x1 : ℕ) (f : ℕ → ℝ) (G : ℕ → ℝ → ℝ)
    (hB : (B : ℝ) ≠ 0) (hsM : Real.sqrt (M : ℝ) ≠ 0) :
    (dirac_eval x1 (fun y1 => dirac_eval (f y1) (fun y2 => G y1 y2))
        = G x1 (f x1))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s) +
              gamma * dot N w (phi s_next)))
    ∧
    ((B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          force_pi sig_pi rho Delta R_act
        = (eta_pi / Real.sqrt (M : ℝ)) *
            (rho * Delta * R_act / (sig_pi ^ 2)))
    ∧
    (i_next + gamma * rho * step02_f_eta M eta psi s -
          step02_f_eta M eta psi s_next
        = (i_next + gamma * rho - 1) +
            (gamma * rho * dot M eta (psi s) -
                dot M eta (psi s_next)) / Real.sqrt (M : ℝ))
    ∧
    (dot M (fun j => eta_mu * (theta_pi j - theta_mu j)) z
        = eta_mu * (dot M theta_pi z - dot M theta_mu z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination x1 f G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hBden : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hsM
    have hscale :
        (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
          = eta_pi / Real.sqrt (M : ℝ) := by
      field_simp [hB, hsM, hBden] <;> ring
    unfold force_pi
    rw [hscale]
  · unfold step02_f_eta
    field_simp [hsM] <;> ring
  · rw [dot_scale_l, dot_sub_l]

end V0183Cert
