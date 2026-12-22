import DMFTFoundations

noncomputable section

namespace V0087Cert

open DMFTFoundations

theorem v0087_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_f rho Delta R_act p_psi f_eta f_eta_next i_next : ℝ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (t3 : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (phi psi : ℕ → Vec) (w w_R eta_n : Vec) (s s_next : ℕ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s)
              + gamma * dot N w (phi s_next)))
    ∧
    (((1 + dot M eta_n (psi s) / Real.sqrt (M : ℝ)) *
          (i_next + gamma * rho * f_eta - f_eta_next))
        = (i_next + gamma * rho * f_eta - f_eta_next)
          + (dot M eta_n (psi s) / Real.sqrt (M : ℝ)) *
              (i_next + gamma * rho * f_eta - f_eta_next))
    ∧
    (((Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ^ 2
            * (f_eta * force_pi sig_pi rho Delta R_act * p_psi)
          + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              (i_next + gamma * rho * f_eta - f_eta_next) * p_psi
          + (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              (i_next + gamma * rho * f_eta - f_eta_next) * f_eta)
        = (rho * Delta * R_act * (1 / sig_pi ^ 2)) *
            ((Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ^ 2
              * f_eta * p_psi)
          + ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * p_psi
              + (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * f_eta) *
              (i_next + gamma * rho * f_eta - f_eta_next)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 :
        dirac_eval t1 (fun y1 =>
            dirac_eval (t2 y1) (fun y2 =>
              dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
      exact eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    have h2 :
        dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3)
          = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
    exact h1.trans h2
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · ring
  · unfold force_pi
    ring

end V0087Cert
