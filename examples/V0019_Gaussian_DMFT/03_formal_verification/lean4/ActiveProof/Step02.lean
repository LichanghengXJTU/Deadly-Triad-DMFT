import DMFTFoundations

noncomputable section

namespace V0019Cert

open DMFTFoundations

theorem v0019_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma etaw etap etamu sigpi sigmu : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (rho Del R psi i_sp f_sp f_s : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s) ∧
    ((etaw / (B * Real.sqrt (N : ℝ))) * (1 * rho * Del * dot N w (phi s)) =
      (etaw / (B * Real.sqrt (N : ℝ))) * rho * Del * dot N w (phi s)) ∧
    ((etap / (B * Real.sqrt (M : ℝ))) * (f_s * rho * Del * (R * psi / sigpi ^ 2)) =
      ((etap / (B * Real.sqrt (M : ℝ))) * (f_s * rho * Del)) * (R * psi / sigpi ^ 2)) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · ring
  constructor
  · ring
  · ring

end V0019Cert
