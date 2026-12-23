import DMFTFoundations

noncomputable section

namespace V0264Cert

open DMFTFoundations

theorem v0264_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (sig_pi gamma eta_w eta_pi eta_f : ℝ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (phi : ℕ → Vec) (w_R : Vec) (P : Param4) (s s_next : ℕ)
    (psi : Vec)
    (c_w c_pi c_eta : ℝ)
    (rho Delta R_act f_eta f_eta_next i_act : ℝ)
    (hc_w : c_w = eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (hc_pi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (hc_eta : c_eta = eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next -
        proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p4_w j) (phi s) +
        gamma * dot N P.p4_w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((Real.sqrt (M : ℝ))⁻¹ * dot M (fun j => P.p4_mu j - P.p4_pi j) psi =
      (Real.sqrt (M : ℝ))⁻¹ * (dot M P.p4_mu psi - dot M P.p4_pi psi)) ∧
    (c_w = eta_w * (1 / ((B : ℝ) * Real.sqrt (N : ℝ)))) ∧
    (c_pi = eta_pi * (1 / ((B : ℝ) * Real.sqrt (M : ℝ)))) ∧
    (c_eta = eta_f * (1 / ((B : ℝ) * Real.sqrt (M : ℝ)))) ∧
    (c_w * f_eta * rho * Delta =
      eta_w * (1 / ((B : ℝ) * Real.sqrt (N : ℝ))) * f_eta * rho * Delta) ∧
    (c_pi * f_eta * force_pi sig_pi rho Delta R_act =
      eta_pi * (1 / ((B : ℝ) * Real.sqrt (M : ℝ))) * f_eta *
        (rho * Delta * R_act * (1 / sig_pi ^ 2))) ∧
    (c_eta * (i_act + gamma * rho * f_eta - f_eta_next) =
      eta_f * (1 / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_act + gamma * rho * f_eta - f_eta_next)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · rw [dot_sub_l]
  · rw [hc_w, div_eq_mul_inv]
    ring
  · rw [hc_pi, div_eq_mul_inv]
    ring
  · rw [hc_eta, div_eq_mul_inv]
    ring
  · rw [hc_w, div_eq_mul_inv]
    ring
  · rw [hc_pi]
    unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · rw [hc_eta, div_eq_mul_inv]
    ring

end V0264Cert

end
