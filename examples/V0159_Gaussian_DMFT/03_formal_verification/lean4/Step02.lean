import DMFTFoundations

noncomputable section

namespace V0159Cert

open DMFTFoundations

theorem v0159_step02_dirac_embedding_and_td_decomp
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N : ℕ) (B : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ) (sig_pi rho Delta R_act : ℝ)
    (tau sig_mu xi R_res eta_w kc phi_scalar : ℝ)
    (hR : R_res = tau + sig_mu * xi) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act
      = (1 / sig_pi ^ 2) * (rho * Delta * R_act)) ∧
    (R_res - tau = sig_mu * xi) ∧
    (((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * kc * rho * Delta * phi_scalar)
      = (eta_w * kc * rho * Delta * phi_scalar) /
          ((B : ℝ) * Real.sqrt (N : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · rw [hR]
    ring
  · rw [div_eq_mul_inv]
    ring

end V0159Cert
