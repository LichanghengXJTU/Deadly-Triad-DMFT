import DMFTFoundations

noncomputable section

namespace V0119Cert

open DMFTFoundations

theorem v0119_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma sig_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (eta_w eta_pi c_w c_pi : ℝ)
    (kc ka psi phif rho Delta R_act : ℝ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ)
    (hcw : c_w = eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (hcpi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) :
    (dirac_eval t1
      (fun y1 => dirac_eval (t2 y1)
        (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (c_w * (kc * rho * Delta * phif)
      = eta_w * kc * rho * Delta * phif / ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (c_pi * (ka * psi) * force_pi sig_pi rho Delta R_act
      = (eta_pi * ka * psi * rho * Delta * R_act /
          ((B : ℝ) * Real.sqrt (M : ℝ))) / sig_pi ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1
          (fun y1 => dirac_eval (t2 y1)
            (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 => G t1 (t2 t1) y3) := by
            exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ) t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [hcw, div_eq_mul_inv]
    ring
  · rw [hcpi]
    unfold force_pi
    rw [div_eq_mul_inv]
    ring

end V0119Cert

end
