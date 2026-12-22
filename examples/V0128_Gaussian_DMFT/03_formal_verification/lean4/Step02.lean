import DMFTFoundations

noncomputable section

namespace V0128Cert

open DMFTFoundations

theorem v0128_step02_dirac_embedding_and_td_decomp
    (N M : ℕ)
    (gamma sig_pi sB : ℝ) (hsB : sB ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho f_eta f_eta_next Delta R_act i_val : ℝ)
    (phi_s psi_s psi_next : ℝ)
    (eta_w eta_pi eta_eta : ℝ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ) (t4 : ℕ → ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    dirac_eval t1
        (fun y1 =>
          dirac_eval (t2 y1)
            (fun y2 =>
              dirac_eval (t3 y1 y2)
                (fun y3 =>
                  dirac_eval (t4 y1 y2 y3)
                    (fun y4 => G y1 y2 y3 y4)))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)) (t4 t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) ∧
    (eta_w / ((sB ^ 2) * Real.sqrt (N : ℝ))) *
          (rho * f_eta * Delta * phi_s) +
        (eta_pi / ((sB ^ 2) * Real.sqrt (M : ℝ))) *
          (force_pi sig_pi rho Delta R_act * psi_s) +
        (eta_eta / ((sB ^ 2) * Real.sqrt (M : ℝ))) *
          ((i_val + gamma * rho * f_eta - f_eta_next) * psi_next) =
      ((sB * (eta_w / ((sB ^ 2) * Real.sqrt (N : ℝ)))) / sB) *
          (rho * f_eta * Delta * phi_s) +
        (eta_pi / ((sB ^ 2) * Real.sqrt (M : ℝ))) *
          (force_pi sig_pi rho Delta R_act * psi_s) +
        (eta_eta / ((sB ^ 2) * Real.sqrt (M : ℝ))) *
          ((i_val + gamma * rho * f_eta - f_eta_next) * psi_next) := by
  constructor
  · rfl
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · have hw :
          (sB * (eta_w / ((sB ^ 2) * Real.sqrt (N : ℝ)))) / sB =
            eta_w / ((sB ^ 2) * Real.sqrt (N : ℝ)) := by
        rw [mul_comm sB (eta_w / ((sB ^ 2) * Real.sqrt (N : ℝ)))]
        rw [mul_div_assoc]
        rw [div_self hsB]
        rw [mul_one]
      simpa [hw]

end V0128Cert
