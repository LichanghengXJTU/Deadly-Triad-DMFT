import DMFTFoundations

noncomputable section

namespace V0056Cert

open DMFTFoundations

def Step02_f_eta (M : ℕ) (eta_vec psi_vec : Vec) : ℝ :=
  1 + ((Real.sqrt (M : ℝ))⁻¹) * dot M eta_vec psi_vec

def Step02_vec_diff (phi : ℕ → Vec) (s : ℕ) (y1 : Param4) : Vec :=
  fun j => y1.p4_w j - phi s j

def Step02_vec_plus (gamma : ℝ) (y1 : Param4) (y2 : Vec) : Vec :=
  fun j => y2 j + gamma * y1.p4_w j

def Step02_inner_body (N M : ℕ) (phi : ℕ → Vec) (psi_cur psi_next : Vec)
    (s : ℕ) (y1 : Param4) (y3 : Vec) : ℝ :=
  dot N y3 (phi s) + dot M y1.p4_pi psi_cur + dot M y1.p4_mu psi_next + dot M y1.p4_aux psi_cur

def Step02_dirac_expr (N M : ℕ) (gamma : ℝ) (phi : ℕ → Vec)
    (psi_cur psi_next : Vec) (s : ℕ) (P : Param4) : ℝ :=
  dirac_eval P
    (fun y1 => dirac_eval (Step02_vec_diff phi s y1)
      (fun y2 => dirac_eval (Step02_vec_plus gamma y1 y2)
        (fun y3 => Step02_inner_body N M phi psi_cur psi_next s y1 y3)))

def Step02_dirac_rhs (N M : ℕ) (gamma : ℝ) (phi : ℕ → Vec)
    (psi_cur psi_next : Vec) (s : ℕ) (P : Param4) : ℝ :=
  Step02_inner_body N M phi psi_cur psi_next s P
    (Step02_vec_plus gamma P (Step02_vec_diff phi s P))

def Step02_force_lhs (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_f kc ka rho Delta R_act phi_val psi_val psi_prime_val isp : ℝ)
    (P : Param4) (psi_cur psi_next : Vec) : ℝ :=
  (eta_w * (((B : ℝ) * Real.sqrt (N : ℝ))⁻¹)) * (kc * rho * Delta * phi_val)
  + (eta_pi * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹)) *
      (ka * force_pi sig_pi rho Delta R_act) * psi_val
  + (eta_f * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹)) *
      (isp + gamma * rho * Step02_f_eta M P.p4_aux psi_cur
        - Step02_f_eta M P.p4_aux psi_next) * psi_prime_val

def Step02_force_rhs (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_f kc ka rho Delta R_act phi_val psi_val psi_prime_val isp : ℝ)
    (P : Param4) (psi_cur psi_next : Vec) : ℝ :=
  (eta_w * kc * rho * Delta * phi_val) * (((B : ℝ) * Real.sqrt (N : ℝ))⁻¹)
  + (eta_pi * ka * force_pi sig_pi rho Delta R_act * psi_val) *
      (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹)
  + (eta_f * (isp + gamma * rho * Step02_f_eta M P.p4_aux psi_cur
          - Step02_f_eta M P.p4_aux psi_next) * psi_prime_val) *
      (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹)

theorem v0056_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_f kc ka rho Delta R_act phi_val psi_val psi_prime_val isp : ℝ)
    (P : Param4)
    (phi : ℕ → Vec)
    (w_R : Vec)
    (psi_cur psi_next : Vec)
    (s s_next : ℕ) :
    Step02_dirac_expr N M gamma phi psi_cur psi_next s P =
      Step02_dirac_rhs N M gamma phi psi_cur psi_next s P
    ∧ proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next - proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p4_w j) (phi s) + gamma * dot N P.p4_w (phi s_next))
    ∧ Step02_force_lhs N M B gamma sig_pi eta_w eta_pi eta_f kc ka rho Delta R_act phi_val psi_val psi_prime_val isp P psi_cur psi_next =
      Step02_force_rhs N M B gamma sig_pi eta_w eta_pi eta_f kc ka rho Delta R_act phi_val psi_val psi_prime_val isp P psi_cur psi_next
    ∧ (isp + gamma * rho * Step02_f_eta M P.p4_aux psi_cur - Step02_f_eta M P.p4_aux psi_next =
        isp + (gamma * rho - 1) + gamma * rho * ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux psi_cur)
          - (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux psi_next) := by
  constructor
  · unfold Step02_dirac_expr Step02_dirac_rhs
    have h := eq06_dirac_embedding_elimination (Y1 := Param4) (Y2 := Vec)
      P (Step02_vec_diff phi s)
      (fun y1 y2 => dirac_eval (Step02_vec_plus gamma y1 y2)
        (fun y3 => Step02_inner_body N M phi psi_cur psi_next s y1 y3))
    rw [h]
    rfl
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
    · constructor
      · unfold Step02_force_lhs Step02_force_rhs
        ring
      · unfold Step02_f_eta
        ring

end V0056Cert

end
