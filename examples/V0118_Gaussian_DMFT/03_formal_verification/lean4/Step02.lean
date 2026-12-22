import DMFTFoundations

noncomputable section

namespace V0118Cert

open DMFTFoundations

theorem v0118_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi fstar rho Delta phi_scalar psi_scalar a_act : ℝ)
    (phi : ℕ → Vec) (w w_R theta_mu theta_pi psi_vec : Vec)
    (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (0.3 + (Real.sqrt (M : ℝ))⁻¹ * dot M theta_mu psi_vec -
        (Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi psi_vec =
      0.3 + (Real.sqrt (M : ℝ))⁻¹ *
        dot M (fun j => theta_mu j - theta_pi j) psi_vec) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (force_pi sig_pi rho Delta
            (a_act - (Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi psi_vec) * psi_scalar) =
      ((eta_pi * rho * Delta *
          (a_act - (Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi psi_vec) * psi_scalar) /
        ((B : ℝ) * Real.sqrt (M : ℝ))) / (sig_pi ^ 2)) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (fstar * rho * Delta * phi_scalar) =
      (eta_w * (fstar * rho * Delta * phi_scalar)) /
        ((B : ℝ) * Real.sqrt (N : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hDirac := eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    simpa only [dirac_eval] using hDirac
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hSub : dot M (fun j => theta_mu j - theta_pi j) psi_vec =
        dot M theta_mu psi_vec - dot M theta_pi psi_vec :=
      dot_sub_l M theta_mu theta_pi psi_vec
    rw [hSub]
    ring
  · unfold force_pi
    simp only [div_eq_mul_inv]
    ring
  · simp only [div_eq_mul_inv]
    ring

end V0118Cert

end
