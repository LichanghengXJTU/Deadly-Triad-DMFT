import DMFTFoundations

noncomputable section

namespace V0115Cert

open DMFTFoundations

theorem v0115_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (hBsqrt : Real.sqrt (B : ℝ) ≠ 0)
    (sig_pi gamma b_mu k_a rho_b Delta_b R_act a_act : ℝ)
    (c_w c_pi k_w k_pi : ℝ)
    (h_kw : k_w = Real.sqrt (B : ℝ) * c_w)
    (h_kpi : k_pi = Real.sqrt (B : ℝ) * c_pi)
    (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu : Vec)
    (s s_next : ℕ)
    (F_w F_pi : ℝ)
    (Y : Type) (t2 : Vec → Y) (G : Vec → Y → ℝ) :
    (dirac_eval w (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G w (t2 w)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi (k_a * rho_b) Delta_b R_act =
      k_a * force_pi sig_pi rho_b Delta_b R_act) ∧
    ((b_mu + proj_V M psi theta_mu s - proj_V M psi theta_pi s) -
        (a_act - proj_V M psi theta_pi s) =
      b_mu + proj_V M psi theta_mu s - a_act) ∧
    (c_w * F_w + c_pi * F_pi =
      (k_w / Real.sqrt (B : ℝ)) * F_w +
        (k_pi / Real.sqrt (B : ℝ)) * F_pi) := by
  constructor
  · exact eq06_dirac_embedding_elimination w t2 G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · dsimp [force_pi]
    ring
  constructor
  · ring
  · rw [h_kw, h_kpi]
    field_simp [hBsqrt]

end V0115Cert
