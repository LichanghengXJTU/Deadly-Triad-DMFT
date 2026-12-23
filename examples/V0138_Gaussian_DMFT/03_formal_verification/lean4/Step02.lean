import DMFTFoundations

noncomputable section

namespace V0138Cert

open DMFTFoundations

theorem v0138_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma eta_w eta_pi eta_mu : ℝ)
    (sig_pi sig_mu : ℝ) (phi : ℕ → Vec)
    (w w_R w_next : Vec) (s s_next : ℕ)
    (rho Delta R_act phi_s psi_s : ℝ)
    (kc ka : ℝ) (th_pi th_mu : ℝ)
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    let c_w : ℝ := eta_w / ((B : ℝ) * Real.sqrt (N : ℝ));
    let c_pi : ℝ := eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ));
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (c_w * kc * rho * Delta * phi_s =
      eta_w * kc * rho * Delta * phi_s / ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (c_pi * ka * (force_pi sig_pi rho Delta R_act) * psi_s =
      (eta_pi * ka * rho * Delta * R_act * psi_s / ((B : ℝ) * Real.sqrt (M : ℝ))) /
        sig_pi ^ 2) ∧
    (eta_mu * (th_pi - th_mu) = eta_mu * th_pi - eta_mu * th_mu) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · simp only [div_eq_mul_inv]
    ring
  · unfold force_pi
    simp only [div_eq_mul_inv]
    ring
  · ring

end V0138Cert
