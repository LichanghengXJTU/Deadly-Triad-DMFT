import DMFTFoundations

noncomputable section

namespace V0205Cert

open DMFTFoundations

def step02_mean (M : ℕ) (b : ℝ) (theta : Vec) (psi : ℕ → Vec) (s : ℕ) : ℝ :=
  b + (Real.sqrt (M : ℝ))⁻¹ * dot M theta (psi s)

def step02_cw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def step02_cpi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def step02_Fw (cw k_c rho delta phi_val : ℝ) : ℝ :=
  cw * k_c * rho * delta * phi_val

def step02_Fpi (cpi f_star rho delta R_act psi_val sig_pi : ℝ) : ℝ :=
  cpi * f_star * psi_val * force_pi sig_pi rho delta R_act

def step02_kw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  Real.sqrt (B : ℝ) * step02_cw B N eta_w

theorem v0205_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma : ℝ) (eta_w eta_pi : ℝ)
    (k_c rho delta R_act f_star sig_pi phi_val psi_val : ℝ)
    (phi psi : ℕ → Vec) (w w_R theta_pi theta_mu : Vec)
    (b_pi b_mu : ℝ) (s s_next : ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval s (fun x => dirac_eval s_next (fun y => dirac_eval (x + y) (fun z => g x y z))) =
      g s s_next (s + s_next)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (step02_mean M b_mu theta_mu psi s - step02_mean M b_pi theta_pi psi s =
      (b_mu - b_pi) +
        (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun j => theta_mu j - theta_pi j) (psi s)) ∧
    (step02_Fw (step02_cw B N eta_w) k_c rho delta phi_val =
      eta_w * k_c * rho * delta * phi_val /
        ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (step02_Fpi (step02_cpi B M eta_pi) f_star rho delta R_act psi_val sig_pi =
      (eta_pi * f_star * rho * delta * R_act * psi_val /
        ((B : ℝ) * Real.sqrt (M : ℝ))) / (sig_pi ^ 2)) ∧
    (step02_kw B N eta_w =
      Real.sqrt (B : ℝ) * eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_inner : ∀ x : ℕ,
        dirac_eval s_next (fun y => dirac_eval (x + y) (fun z => g x y z)) =
          g x s_next (x + s_next) := by
      intro x
      exact eq06_dirac_embedding_elimination s_next (fun y => x + y) (fun y z => g x y z)
    exact h_inner s
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold step02_mean
    rw [dot_sub_l M theta_mu theta_pi (psi s)]
    ring
  · unfold step02_Fw step02_cw
    ring
  · unfold step02_Fpi step02_cpi force_pi
    ring
  · unfold step02_kw step02_cw
    ring

end V0205Cert

end
