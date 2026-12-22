import DMFTFoundations

noncomputable section

namespace V0071Cert

open DMFTFoundations

theorem v0071_step02_dirac_embedding_and_td_decomp
    (N : ℕ) (gamma sig_pi k0 rho Delta R_act : ℝ)
    (phi : ℕ → Vec) (Theta : Param3) (w_R : Vec)
    (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) ∧
      (proj_V N phi w_R s + gamma * proj_V N phi Theta.p_w s_next -
          proj_V N phi Theta.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - Theta.p_w j) (phi s) +
            gamma * dot N Theta.p_w (phi s_next))) ∧
      (dot N (fun j => (k0 * rho * Delta) * (phi s j)) (phi s_next) =
        (k0 * rho * Delta) * dot N (phi s) (phi s_next)) ∧
      (force_pi sig_pi rho Delta R_act =
        (rho * Delta * R_act) * (1 / sig_pi ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi Theta.p_w w_R s s_next
  · exact dot_scale_l N (k0 * rho * Delta) (phi s) (phi s_next)
  · simpa only [force_pi, div_eq_mul_inv, one_div, one_mul]

end V0071Cert
