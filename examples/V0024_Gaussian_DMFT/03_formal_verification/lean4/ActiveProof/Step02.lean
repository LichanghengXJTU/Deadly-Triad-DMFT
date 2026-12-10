import DMFTFoundations

noncomputable section

namespace V0024Cert

open DMFTFoundations

theorem v0024_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma rho f_s f_sp i_sp k0 fstar R Delta c_w c_pi c_mu : ℝ)
    (a b c xi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ) :
    (((dirac_eval a
          (fun y1 : ℝ =>
            dirac_eval (y1 + b)
              (fun y2 : ℝ =>
                dirac_eval (y1 + y2 + c)
                  (fun y3 : ℝ => y1 + y2 + y3))) =
        (a + (a + b) + (a + (a + b) + c))) ∧
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))) ∧
      (i_sp + gamma * rho * f_s - f_sp =
        (i_sp - f_sp) + gamma * rho * f_s)) ∧
      (c_w * (k0 * rho * Delta * f_s) +
          c_pi * (fstar * rho * Delta * R * xi) +
          c_mu * (0 : ℝ) =
        (rho * Delta) * (c_w * k0 * f_s + c_pi * fstar * R * xi)) := by
  refine ⟨⟨⟨?dirac, ?td⟩, ?res⟩, ?force⟩
  · calc
      dirac_eval a
          (fun y1 : ℝ =>
            dirac_eval (y1 + b)
              (fun y2 : ℝ =>
                dirac_eval (y1 + y2 + c)
                  (fun y3 : ℝ => y1 + y2 + y3)))
          = dirac_eval (a + (a + b) + c)
              (fun y3 : ℝ => a + (a + b) + y3) := by
              exact eq06_dirac_embedding_elimination a (fun y : ℝ => y + b)
                (fun y1 y2 =>
                  dirac_eval (y1 + y2 + c) (fun y3 : ℝ => y1 + y2 + y3))
      _ = a + (a + b) + (a + (a + b) + c) := by
              simp [dirac_eval]
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · ring
  · ring

end V0024Cert

end
