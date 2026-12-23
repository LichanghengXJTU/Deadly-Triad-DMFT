import DMFTFoundations

noncomputable section

namespace V0147Cert

open DMFTFoundations

theorem v0147_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_mu eta_w eta_pi eta_f rho Delta R_act f_eta f_eta_b i_n_b b_mu : ℝ)
    (n : ℕ)
    (phi : ℕ → Vec) (w w_R theta_mu theta_pi psi psi_next v : Vec)
    (s s_next : ℕ)
    (h_sig : sig_pi ≠ 0)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval t1
        (fun y1 =>
          dirac_eval (t2 y1)
            (fun y2 =>
              dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act) ∧
    (dot M
        (fun j =>
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            (force_pi sig_pi rho Delta R_act * psi j)) v =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi rho Delta R_act * dot M psi v) ∧
    (dot M
        (fun j =>
          (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            ((i_n_b + gamma * rho * f_eta_b - f_eta) * psi_next j)) v =
      (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_n_b + gamma * rho * f_eta_b - f_eta) * dot M psi_next v) ∧
    (((1 - eta_mu) ^ n * b_mu +
          (Real.sqrt (M : ℝ))⁻¹ * dot M theta_mu psi) -
        (Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi psi =
      (1 - eta_mu) ^ n * b_mu +
        (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun j => theta_mu j - theta_pi j) psi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 :=
      eq06_dirac_embedding_elimination (t1 := t1) (t2 := t2)
        (G := fun y1 y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    rw [h1]
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    exact div_mul_cancel₀ (rho * Delta * R_act) (pow_ne_zero 2 h_sig)
  · rw [dot_scale_l M (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
        (fun j => force_pi sig_pi rho Delta R_act * psi j) v]
    rw [dot_scale_l M (force_pi sig_pi rho Delta R_act) psi v]
    ring
  · rw [dot_scale_l M (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)))
        (fun j => (i_n_b + gamma * rho * f_eta_b - f_eta) * psi_next j) v]
    rw [dot_scale_l M (i_n_b + gamma * rho * f_eta_b - f_eta) psi_next v]
    ring
  · rw [dot_sub_l M theta_mu theta_pi psi]
    ring

end V0147Cert

end
