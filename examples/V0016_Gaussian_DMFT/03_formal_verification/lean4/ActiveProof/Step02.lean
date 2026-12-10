import DMFTFoundations

noncomputable section

namespace V0016Cert

open DMFTFoundations

theorem v0016_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (i_sp rho f_s f_sp : ℝ) :
    ((dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
      ((proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
          (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
        (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s))) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · ring

end V0016Cert

end
