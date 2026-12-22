import DMFTFoundations

noncomputable section

namespace V0070Cert

open DMFTFoundations

theorem v0070_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hB : 0 < B)
    (sN sM : ℝ) (hsN : sN ≠ 0) (hsM : sM ≠ 0)
    (sig_pi gamma eta_w eta_pi eta_f rho Delta_R R_act f_eta : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi_s psi_s psi_sp i_Sprime f_eta_sp : ℝ)
    (w w_R eta_vec : Vec) (phi psi : ℕ → Vec)
    (s s' : ℕ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    : (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s' - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s')))
    ∧ ((eta_w / ((B : ℝ) * sN)) * ((B : ℝ) * (rho * Delta_R * phi_s)) =
        (eta_w / sN) * (rho * Delta_R * phi_s))
    ∧ ((eta_pi / ((B : ℝ) * sM)) *
          ((B : ℝ) * (f_eta * force_pi sig_pi rho Delta_R R_act * psi_s)) =
        (eta_pi / sM) *
          (f_eta * (rho * Delta_R * R_act / sig_pi ^ 2) * psi_s))
    ∧ ((eta_f / ((B : ℝ) * sM)) *
          ((B : ℝ) * ((i_Sprime + gamma * rho * f_eta - f_eta_sp) * psi_sp)) =
        (eta_f / sM) *
          ((i_Sprime + gamma * rho * f_eta - f_eta_sp) * psi_sp))
    ∧ (sM * (1 + dot M eta_vec (psi s') / sM) = sM + dot M eta_vec (psi s')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s'
  · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    field_simp [hBne, hsN] <;> ring
  · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    unfold force_pi
    field_simp [hBne, hsM, hsig2] <;> ring
  · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    field_simp [hBne, hsM] <;> ring
  · field_simp [hsM] <;> ring

end V0070Cert
