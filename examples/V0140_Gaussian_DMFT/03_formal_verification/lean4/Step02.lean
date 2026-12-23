import DMFTFoundations
noncomputable section
namespace V0140Cert
open DMFTFoundations

theorem v0140_step02_dirac_embedding_and_td_decomp
    (N M : ℕ) (gamma sig_pi : ℝ)
    (X0 X1 : Param4)
    (phi : ℕ → Vec)
    (psi_s psi_sp : Vec)
    (rho Delta R_act f_eta i_src c_pi : ℝ)
    (s s_next : ℕ)
    (Gdirac : Vec → Vec → Vec → Vec → ℝ) :
    (dirac_eval X1.p4_w (fun next_w =>
      dirac_eval X1.p4_pi (fun next_pi =>
        dirac_eval X1.p4_mu (fun next_mu =>
          dirac_eval X1.p4_aux (fun next_eta =>
            Gdirac next_w next_pi next_mu next_eta))))
      = Gdirac X1.p4_w X1.p4_pi X1.p4_mu X1.p4_aux)
    ∧
    (proj_V N phi X1.p4_w s + gamma * proj_V N phi X0.p4_w s_next - proj_V N phi X0.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => X1.p4_w j - X0.p4_w j) (phi s) +
          gamma * dot N X0.p4_w (phi s_next)))
    ∧
    (dot M (fun j => c_pi * (force_pi sig_pi rho Delta R_act * f_eta) * psi_s j) X0.p4_pi =
      c_pi * f_eta * (rho * Delta * R_act * (1 / sig_pi ^ 2)) * dot M psi_s X0.p4_pi)
    ∧
    (i_src + gamma * rho * (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M X0.p4_aux psi_s)
        - (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M X0.p4_aux psi_sp)
      = (i_src - 1) + gamma * rho +
        (Real.sqrt (M : ℝ))⁻¹ *
          (gamma * rho * dot M X0.p4_aux psi_s - dot M X0.p4_aux psi_sp)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dirac_eval
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi X0.p4_w X1.p4_w s s_next
  · rw [dot_scale_l M (c_pi * (force_pi sig_pi rho Delta R_act * f_eta)) psi_s X0.p4_pi]
    rw [one_div]
    unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · ring

end V0140Cert
