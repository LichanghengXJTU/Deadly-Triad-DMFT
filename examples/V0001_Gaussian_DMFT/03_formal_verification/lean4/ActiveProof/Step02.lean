import DMFTFoundations

noncomputable section

namespace V0001Cert

open DMFTFoundations

theorem v0001_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma rho deltaB deltaL phi_val psi_val Ract sig_pi : ℝ)
    (c_w c_p k_c k_a kw kp sqrtB F_w F_p i_sp f_sp f_s : ℝ)
    (w w_R : Vec) (phi psi : ℕ → Vec) (s s_next : ℕ)
    (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (hkw : kw = sqrtB * c_w)
    (hkp : kp = sqrtB * c_p)
    (hsqrt : sqrtB * sqrtB = (B : ℝ)) :
    (dirac_eval s (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G s (t2 s)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((i_sp + gamma * rho * f_s - f_sp) = (i_sp - f_sp) + gamma * rho * f_s) ∧
    (c_w * (B : ℝ) * k_c * F_w + c_p * (B : ℝ) * k_a * F_p =
      kw * (sqrtB * k_c * F_w) + kp * (sqrtB * k_a * F_p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination s t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · ring
  · have hB : (B : ℝ) = sqrtB * sqrtB := hsqrt.symm
    rw [hkw, hkp, hB]
    ring

end V0001Cert
