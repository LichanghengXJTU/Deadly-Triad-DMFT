import DMFTFoundations

noncomputable section

namespace V0052Cert

open DMFTFoundations

def Step02_c_w (N B : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_c_pi (M B : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_F_w (kc rho Delta phi_val : ℝ) : ℝ :=
  kc * rho * Delta * phi_val

def Step02_F_pi (sig_pi rho Delta R_act psi_val : ℝ) : ℝ :=
  force_pi sig_pi rho Delta R_act * psi_val

theorem v0052_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_w eta_pi kc : ℝ)
    (sig_pi rho Delta R_act phi_val psi_val : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    {Y1 Y2 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
        = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (Step02_c_w N B eta_w * Step02_F_w kc rho Delta phi_val
        = (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
            (kc * rho * Delta * phi_val)) ∧
    (Step02_c_pi M B eta_pi * Step02_F_pi sig_pi rho Delta R_act psi_val
        = (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            ((rho * Delta * R_act / (sig_pi ^ 2)) * psi_val)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rfl
  · rfl

end V0052Cert

end
