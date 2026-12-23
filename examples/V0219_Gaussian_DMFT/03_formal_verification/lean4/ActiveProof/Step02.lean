import DMFTFoundations

noncomputable section

namespace V0219Cert

open DMFTFoundations

theorem v0219_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M : ℕ) (gamma : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (sig_pi rho_b Delta_b R_b f_eta f_eta_next i_n : ℝ)
    (psi_b psi_next : Vec) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (dot M
        (fun j => (f_eta * force_pi sig_pi rho_b Delta_b R_b) * psi_b j)
        psi_next =
      (f_eta * rho_b * Delta_b * (R_b / (sig_pi ^ 2))) *
        dot M psi_b psi_next) ∧
    (i_n + gamma * rho_b * f_eta - f_eta_next =
      (i_n - f_eta_next) + gamma * rho_b * f_eta) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [dot_scale_l M
      (f_eta * force_pi sig_pi rho_b Delta_b R_b) psi_b psi_next]
    unfold force_pi
    ring
  · ring

end V0219Cert
