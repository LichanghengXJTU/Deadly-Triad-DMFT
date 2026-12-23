import DMFTFoundations

noncomputable section

namespace V0199Cert

open DMFTFoundations

theorem v0199_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi : ℝ)
    (h_sigpi : sig_pi ≠ 0)
    (P : Param3)
    (w_R : Vec) (phi : ℕ → Vec) (s s_next : ℕ)
    (u1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → ℝ)
    (eta_mu rho Delta R_act psiVal C_pi theta_pi theta_mu : ℝ)
    (rho_b Delta_b R_b psi_b : ℕ → ℝ) :
    (dirac_eval u1
      (fun y1 => dirac_eval (t2 y1)
        (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => H y1 y2 y3)))
      = H u1 (t2 u1) (t3 u1 (t2 u1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) + gamma * dot N P.p_w (phi s_next)))
    ∧ (force_pi sig_pi rho Delta R_act =
        (rho * Delta * R_act / sig_pi) / sig_pi)
    ∧ (C_pi * force_pi sig_pi rho Delta R_act * psiVal =
        (C_pi * rho * Delta * R_act * psiVal) / (sig_pi ^ 2))
    ∧ (dot M (fun j => P.p_pi j + P.p_mu j) P.p_w =
        dot M P.p_pi P.p_w + dot M P.p_mu P.p_w)
    ∧ (sumN B (fun b => C_pi * (force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) * psi_b b)) =
        C_pi * sumN B (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) * psi_b b))
    ∧ (eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := eq06_dirac_embedding_elimination u1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => H y1 y2 y3))
    calc
      dirac_eval u1
          (fun y1 => dirac_eval (t2 y1)
            (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => H y1 y2 y3)))
          = dirac_eval (t3 u1 (t2 u1)) (fun y3 => H u1 (t2 u1) y3) := h1
      _ = H u1 (t2 u1) (t3 u1 (t2 u1)) := by
          rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · unfold force_pi
    ring_nf
  · unfold force_pi
    ring_nf
  · exact dot_add_l M P.p_pi P.p_mu P.p_w
  · exact sumN_scale_l B C_pi (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) * psi_b b)
  · ring

end V0199Cert
