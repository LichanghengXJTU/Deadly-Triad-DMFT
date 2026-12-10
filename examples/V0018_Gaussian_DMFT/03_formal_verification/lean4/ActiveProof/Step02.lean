import DMFTFoundations

noncomputable section

namespace V0018Cert

open DMFTFoundations

theorem v0018_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma eta_w eta_pi k0 : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (y1 : ℝ) (t2 t3 : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (c_w k_w c_pi k_pi F_w F_pi rho f_s i_sp f_sp : ℝ)
    (hcw : k_w = Real.sqrt (B : ℝ) * c_w)
    (hcpi : k_pi = Real.sqrt (M : ℝ) * c_pi)
    (hBsqrt : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ))
    (hMsqrt : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ)) :
    dirac_eval y1 (fun a => dirac_eval (t2 a) (fun b => dirac_eval (t3 b) (fun c => G a b c))) =
      G y1 (t2 y1) (t3 (t2 y1)) ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) ∧
    c_w * (B : ℝ) * F_w = k_w * Real.sqrt (B : ℝ) * F_w ∧
    c_pi * (M : ℝ) * F_pi = k_pi * Real.sqrt (M : ℝ) * F_pi ∧
    i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s := by
  constructor
  · calc
      dirac_eval y1 (fun a => dirac_eval (t2 a) (fun b => dirac_eval (t3 b) (fun c => G a b c)))
          = dirac_eval (t2 y1) (fun b => dirac_eval (t3 b) (fun c => G y1 b c)) := by
              exact eq06_dirac_embedding_elimination y1 t2
                (fun a b => dirac_eval (t3 b) (fun c => G a b c))
      _ = G y1 (t2 y1) (t3 (t2 y1)) := by
              exact eq06_dirac_embedding_elimination (t2 y1) t3
                (fun b c => G y1 b c)
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · calc
          c_w * (B : ℝ) * F_w =
              c_w * (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * F_w := by
            rw [hBsqrt]
          _ = (Real.sqrt (B : ℝ) * c_w) * Real.sqrt (B : ℝ) * F_w := by
            ring
          _ = k_w * Real.sqrt (B : ℝ) * F_w := by
            rw [hcw]
      · constructor
        · calc
            c_pi * (M : ℝ) * F_pi =
                c_pi * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * F_pi := by
              rw [hMsqrt]
            _ = (Real.sqrt (M : ℝ) * c_pi) * Real.sqrt (M : ℝ) * F_pi := by
              ring
            _ = k_pi * Real.sqrt (M : ℝ) * F_pi := by
              rw [hcpi]
        · ring

end V0018Cert
