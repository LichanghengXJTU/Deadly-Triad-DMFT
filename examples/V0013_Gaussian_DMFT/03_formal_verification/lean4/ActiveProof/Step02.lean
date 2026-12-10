import DMFTFoundations

noncomputable section

namespace V0013Cert

open DMFTFoundations

theorem v0013_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma eta_w eta_pi eta_mu eta_f rho Delta R_act i_sp f_s f_sp sig_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((1 + eta_f / Real.sqrt (M : ℝ)) * rho * Delta * f_s =
      rho * Delta * f_s + (eta_f / Real.sqrt (M : ℝ)) * rho * Delta * f_s) ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · ring
  · ring

end V0013Cert
