import DMFTFoundations

noncomputable section

namespace V0008Cert

open DMFTFoundations

theorem v0008_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 Y4 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (t4 : Y1 → Y2 → Y3 → Y4)
    (G : Y1 → Y2 → Y3 → Y4 → ℝ)
    (N M B : ℕ) (gamma rho f_s f_sp i_sp : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ) :
    dirac_eval t1
        (fun y1 =>
          dirac_eval (t2 y1)
            (fun y2 =>
              dirac_eval (t3 y1 y2)
                (fun y3 =>
                  dirac_eval (t4 y1 y2 y3)
                    (fun y4 => G y1 y2 y3 y4))))
      = G t1 (t2 t1) (t3 t1 (t2 t1))
          (t4 t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (i_sp + gamma * rho * f_s - f_sp =
      (i_sp - f_sp) + gamma * rho * f_s) := by
  constructor
  · calc
      dirac_eval t1
          (fun y1 =>
            dirac_eval (t2 y1)
              (fun y2 =>
                dirac_eval (t3 y1 y2)
                  (fun y3 =>
                    dirac_eval (t4 y1 y2 y3)
                      (fun y4 => G y1 y2 y3 y4))))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 =>
                dirac_eval (t4 t1 (t2 t1) y3)
                  (fun y4 => G t1 (t2 t1) y3 y4)) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 =>
                dirac_eval (t3 y1 y2)
                  (fun y3 =>
                    dirac_eval (t4 y1 y2 y3)
                      (fun y4 => G y1 y2 y3 y4)))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1))
            (t4 t1 (t2 t1) (t3 t1 (t2 t1))) := by
            exact eq06_dirac_embedding_elimination (t3 t1 (t2 t1))
              (fun y3 => t4 t1 (t2 t1) y3)
              (fun y3 y4 => G t1 (t2 t1) y3 y4)
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · ring

end V0008Cert
