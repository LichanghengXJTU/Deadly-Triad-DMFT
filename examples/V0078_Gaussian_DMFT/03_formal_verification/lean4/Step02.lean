import DMFTFoundations

noncomputable section

namespace V0078Cert

open DMFTFoundations

def step02_coupling_pi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def step02_coupling_eta (B M : ℕ) (eta_f : ℝ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

def step02_eta_field (M : ℕ) (eta_vec : Vec) (psi : ℕ → Vec) (s : ℕ) : ℝ :=
  1 + (Real.sqrt (M : ℝ))⁻¹ * dot M eta_vec (psi s)

def step02_dirac_inner (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec)
    (tau xi : ℝ) (y1 y2 : ℕ) : ℝ :=
  proj_V N phi w y1 + gamma * proj_V N phi w_R y2
    + tau * (y1 : ℝ) + xi * (y2 : ℝ)

theorem v0078_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi sig_mu tau xi eta_w eta_pi eta_f : ℝ)
    (phi psi : ℕ → Vec) (w w_R eta_vec : Vec) (s s_next : ℕ)
    (rho Delta R_act k_a f_eta_p i_src m_mu_n m_pi_n : ℝ) :
    ((dirac_eval (s : ℕ) (fun y1 : ℕ =>
        dirac_eval (s_next : ℕ) (fun y2 : ℕ =>
          step02_dirac_inner N gamma phi w w_R tau xi y1 y2)))
      = proj_V N phi w s + gamma * proj_V N phi w_R s_next
          + tau * (s : ℝ) + xi * (s_next : ℝ)) ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) ∧
    force_pi sig_pi rho Delta R_act =
      (1 / (sig_pi ^ 2)) * (rho * Delta * R_act) ∧
    step02_coupling_pi B M eta_pi * force_pi sig_pi rho Delta R_act =
      eta_pi * (rho * Delta * R_act) /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) ∧
    tau - (m_mu_n - m_pi_n) = (tau - m_mu_n) + m_pi_n ∧
    step02_eta_field M eta_vec psi s - 1 =
      (Real.sqrt (M : ℝ))⁻¹ * dot M eta_vec (psi s) ∧
    step02_coupling_eta B M eta_f * (i_src + gamma * rho * k_a - f_eta_p) =
      eta_f * ((i_src - f_eta_p) + gamma * rho * k_a) /
        ((B : ℝ) * Real.sqrt (M : ℝ)) := by

  have hD :
      (dirac_eval (s : ℕ) (fun y1 : ℕ =>
        dirac_eval (s_next : ℕ) (fun y2 : ℕ =>
          step02_dirac_inner N gamma phi w w_R tau xi y1 y2)))
      = proj_V N phi w s + gamma * proj_V N phi w_R s_next
          + tau * (s : ℝ) + xi * (s_next : ℝ) := by
    exact eq06_dirac_embedding_elimination (s : ℕ) (fun _ : ℕ => (s_next : ℕ))
      (fun y1 y2 : ℕ => step02_dirac_inner N gamma phi w w_R tau xi y1 y2)

  have hTD :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next

  have hForce :
      force_pi sig_pi rho Delta R_act =
        (1 / (sig_pi ^ 2)) * (rho * Delta * R_act) := by
    unfold force_pi
    ring_nf

  have hCouplingPi :
      step02_coupling_pi B M eta_pi * force_pi sig_pi rho Delta R_act =
        eta_pi * (rho * Delta * R_act) /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    unfold step02_coupling_pi force_pi
    ring_nf

  have hRes :
      tau - (m_mu_n - m_pi_n) = (tau - m_mu_n) + m_pi_n := by
    ring

  have hEtaField :
      step02_eta_field M eta_vec psi s - 1 =
        (Real.sqrt (M : ℝ))⁻¹ * dot M eta_vec (psi s) := by
    unfold step02_eta_field
    ring

  have hEtaCoupling :
      step02_coupling_eta B M eta_f * (i_src + gamma * rho * k_a - f_eta_p) =
        eta_f * ((i_src - f_eta_p) + gamma * rho * k_a) /
          ((B : ℝ) * Real.sqrt (M : ℝ)) := by
    unfold step02_coupling_eta
    ring_nf

  constructor
  · exact hD
  constructor
  · exact hTD
  constructor
  · exact hForce
  constructor
  · exact hCouplingPi
  constructor
  · exact hRes
  constructor
  · exact hEtaField
  · exact hEtaCoupling

end V0078Cert
