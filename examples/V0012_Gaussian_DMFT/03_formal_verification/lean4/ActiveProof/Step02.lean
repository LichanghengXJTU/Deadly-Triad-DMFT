import DMFTFoundations

noncomputable section

namespace V0012Cert

open DMFTFoundations

theorem v0012_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma eta_w eta_f i_sp f_s f_sp rho kfac : ℝ)
    (phi psi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ) :
    (dirac_eval s (fun s1 =>
        dirac_eval s_next (fun s2 =>
          proj_V N phi w_R s1 + gamma * proj_V N phi w s2 - proj_V N phi w s1))
      = proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s)
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s)
    ∧
    ((1 + eta_f / Real.sqrt (M : ℝ)) * kfac =
      kfac + (eta_f / Real.sqrt (M : ℝ)) * kfac)
    ∧
    ((1 + eta_f / Real.sqrt (M : ℝ)) - 1 = eta_f / Real.sqrt (M : ℝ)) := by
  constructor
  · exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ)
      s (fun _ => s_next)
      (fun y1 y2 => proj_V N phi w_R y1 + gamma * proj_V N phi w y2 - proj_V N phi w y1)
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · ring
  constructor
  · ring
  · ring

end V0012Cert
