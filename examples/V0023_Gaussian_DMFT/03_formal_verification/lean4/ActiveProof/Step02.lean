import DMFTFoundations

noncomputable section

namespace V0023Cert

open DMFTFoundations

theorem v0023_step02_dirac_embedding_and_td_decomp
    (Y1 Y2 Y3 : Type) (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G2 : Y1 → Y2 → ℝ) (G3 : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (gamma eta_w eta_pi eta_mu : ℝ)
    (c_w c_pi c_mu k_w k_pi k_mu F_w F_pi F_mu : ℝ)
    (hB : Real.sqrt (B : ℝ) ≠ 0)
    (hc_w : c_w = eta_w / (B * Real.sqrt (N : ℝ)))
    (hc_pi : c_pi = eta_pi / (B * Real.sqrt (M : ℝ)))
    (hc_mu : c_mu = eta_mu / (B * Real.sqrt (M : ℝ)))
    (hk_w : k_w = Real.sqrt (B : ℝ) * c_w)
    (hk_pi : k_pi = Real.sqrt (B : ℝ) * c_pi)
    (hk_mu : k_mu = Real.sqrt (B : ℝ) * c_mu)
    (hF_mu : F_mu = 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (i_sp gamma_res rho_res f_s f_sp : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G2 y1 y2))
        = G2 t1 (t2 t1)) ∧
    (dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G3 y1 y2 y3)))
        = G3 t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (c_w * F_w + c_pi * F_pi + c_mu * F_mu
        = (k_w / Real.sqrt (B : ℝ)) * F_w + (k_pi / Real.sqrt (B : ℝ)) * F_pi
            + (k_mu / Real.sqrt (B : ℝ)) * F_mu) ∧
    (i_sp + gamma_res * rho_res * f_s - f_sp
        = (i_sp - f_sp) + gamma_res * rho_res * f_s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G2
  · exact eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G3 y1 y2 y3))
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hw : k_w / Real.sqrt (B : ℝ) = c_w := by
      rw [hk_w, div_eq_mul_inv, mul_comm (Real.sqrt (B : ℝ)) c_w, mul_assoc,
        mul_inv_cancel₀ hB, mul_one]
    have hp : k_pi / Real.sqrt (B : ℝ) = c_pi := by
      rw [hk_pi, div_eq_mul_inv, mul_comm (Real.sqrt (B : ℝ)) c_pi, mul_assoc,
        mul_inv_cancel₀ hB, mul_one]
    have hm : k_mu / Real.sqrt (B : ℝ) = c_mu := by
      rw [hk_mu, div_eq_mul_inv, mul_comm (Real.sqrt (B : ℝ)) c_mu, mul_assoc,
        mul_inv_cancel₀ hB, mul_one]
    rw [hF_mu, hw, hp, hm]
  · ring

end V0023Cert
