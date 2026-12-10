import DMFTFoundations

noncomputable section

namespace V0005Cert

open DMFTFoundations

theorem v0005_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (i_sp f_sp f_s rho : ℝ)
    (c_w c_pi k_c k_a rhoForce Delta phiForce psiForce RForce : ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s) ∧
    (c_w * k_c * rhoForce * Delta * phiForce +
        c_pi * k_a * rhoForce * Delta * RForce * psiForce =
      rhoForce * Delta *
        (c_w * k_c * phiForce + c_pi * k_a * RForce * psiForce)) := by
  constructor
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
              exact eq06_dirac_embedding_elimination t1 t2
                (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · ring
      · ring

end V0005Cert
