import DMFTFoundations

noncomputable section

namespace V0075Cert

open DMFTFoundations

def step02_force_w (k_c rho Delta phi_val : ℝ) : ℝ :=
  k_c * rho * Delta * phi_val

def step02_tau_residual (M : ℕ) (psi : ℕ → Vec) (b_mu : ℝ)
    (theta_mu theta_pi : Vec) (s : ℕ) : ℝ :=
  b_mu + proj_V M psi theta_mu s - proj_V M psi theta_pi s

theorem v0075_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi : ℝ)
    (rho Delta R_act k_c phi_val b_mu : ℝ)
    (Fbatch : ℕ → ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu : Vec)
    (s s_next : ℕ)
    (t1 : Vec × Vec × Vec)
    (t2 : (Vec × Vec × Vec) → Vec × Vec × Vec)
    (G : (Vec × Vec × Vec) → (Vec × Vec × Vec) → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next))) ∧
    (step02_tau_residual M psi b_mu theta_mu theta_pi s =
        b_mu + proj_V M psi (fun j => theta_mu j - theta_pi j) s) ∧
    (force_pi sig_pi rho Delta R_act =
        (1 / sig_pi ^ 2) * (rho * Delta * R_act)) ∧
    (step02_force_w k_c rho Delta phi_val =
        (rho * Delta) * (k_c * phi_val)) ∧
    (sumN B (fun b => rho * Delta * Fbatch b) =
        (rho * Delta) * sumN B Fbatch) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · unfold step02_tau_residual proj_V
    rw [dot_sub_l]
    ring
  constructor
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  constructor
  · unfold step02_force_w
    ring
  · exact sumN_scale_l B (rho * Delta) Fbatch

end V0075Cert
