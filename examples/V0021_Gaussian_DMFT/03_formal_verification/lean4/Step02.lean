import DMFTFoundations

noncomputable section

namespace V0021Cert

open DMFTFoundations

theorem v0021_step02_dirac_embedding_and_td_decomp
    (t1 : ℝ) (t2 : ℝ → ℝ) (t3 : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (N M B : ℕ)
    (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next_idx : ℕ)
    (eta_w eta_pi eta_f rho Delta R_act sig_pi f_eta psi_s psi_next s_next_val f_next : ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next_idx - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next_idx))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta * psi_s) =
      eta_w * rho * Delta * psi_s / ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (f_eta * force_pi sig_pi rho Delta R_act * psi_s) =
      eta_pi * f_eta * force_pi sig_pi rho Delta R_act * psi_s /
        ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (s_next_val + gamma * rho * f_eta - f_next =
      gamma * rho * f_eta + (s_next_val - f_next)) ∧
    (((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (s_next_val + gamma * rho * f_eta - f_next) * psi_next) =
      eta_f * (gamma * rho * f_eta + (s_next_val - f_next)) * psi_next /
        ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) :=
          eq06_dirac_embedding_elimination t1 t2
            (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next_idx
  · simp only [div_eq_mul_inv]
    ring
  · simp only [div_eq_mul_inv]
    ring
  · ring
  · simp only [div_eq_mul_inv]
    ring

end V0021Cert
