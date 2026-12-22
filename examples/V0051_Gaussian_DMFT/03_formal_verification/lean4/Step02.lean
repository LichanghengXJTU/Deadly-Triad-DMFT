import DMFTFoundations

noncomputable section

namespace V0051Cert

open DMFTFoundations

def Step02_cw (eta_w : ℝ) (B N : ℕ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (eta_pi : ℝ) (B M : ℕ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (eta_f : ℝ) (B M : ℕ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_force_w (eta_w : ℝ) (B N : ℕ)
    (k0 rho Delta phi_s : ℝ) : ℝ :=
  Step02_cw eta_w B N * (k0 * rho * Delta * phi_s)

def Step02_force_pi_scaled (eta_pi : ℝ) (B M : ℕ)
    (sig_pi rho Delta R_act : ℝ) : ℝ :=
  Step02_cpi eta_pi B M * force_pi sig_pi rho Delta R_act

def Step02_force_eta_scaled (eta_f : ℝ) (B M : ℕ)
    (ireward gamma rho feta fetaPrime psiPrime : ℝ) : ℝ :=
  Step02_ceta eta_f B M *
    ((ireward + gamma * rho * feta - fetaPrime) * psiPrime)

theorem v0051_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2)
    (G : Y1 → Y2 → ℝ)
    (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (eta_w eta_pi eta_f sig_pi sig_mu rho Delta R_act tau xi : ℝ)
    (k0 phi_s feta fetaPrime psiPrime ireward : ℝ) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) ∧
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
          proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next))) ∧
      (force_pi sig_pi rho Delta (tau + sig_mu * xi) =
        force_pi sig_pi rho Delta tau +
          force_pi sig_pi rho Delta (sig_mu * xi)) ∧
      (Step02_force_pi_scaled eta_pi B M sig_pi rho Delta R_act =
        eta_pi * rho * Delta * R_act /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
      (Step02_force_w eta_w B N k0 rho Delta phi_s =
        eta_w * (k0 * rho * Delta * phi_s) /
          ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
      (Step02_force_eta_scaled eta_f B M ireward gamma rho feta fetaPrime
          psiPrime =
        eta_f * ((ireward + gamma * rho * feta - fetaPrime) * psiPrime) /
          ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · unfold force_pi
    rw [← add_div]
    rw [show rho * Delta * (tau + sig_mu * xi) =
        rho * Delta * tau + rho * Delta * (sig_mu * xi) by ring]
  constructor
  · unfold Step02_force_pi_scaled Step02_cpi force_pi
    rw [div_mul_div_comm]
    rw [show eta_pi * (rho * Delta * R_act) =
        eta_pi * rho * Delta * R_act by ring]
  constructor
  · unfold Step02_force_w Step02_cw
    rw [div_mul_eq_mul_div]
  · unfold Step02_force_eta_scaled Step02_ceta
    rw [div_mul_eq_mul_div]

end V0051Cert
