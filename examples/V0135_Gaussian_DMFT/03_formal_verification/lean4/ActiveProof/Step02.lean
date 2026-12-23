import DMFTFoundations

noncomputable section

namespace V0135Cert

open DMFTFoundations

theorem v0135_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (sig_pi eta_w eta_pi eta_mu gamma rho Delta R_act ka b_mu : ℝ)
    (phi psi : ℕ → Vec) (P : Param3) (w_R : Vec) (s s_next n : ℕ)
    (hN : 0 < (N : ℝ)) (hM : 0 < (M : ℝ)) (hB : (B : ℝ) ≠ 0)
    (hspi : sig_pi ≠ 0) :
    (dirac_eval s
        (fun y1 => dirac_eval (dot N P.p_w (phi y1))
          (fun y2 => y2 + proj_V N phi P.p_w y1))
      = dot N P.p_w (phi s) + proj_V N phi P.p_w s) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s)
            + gamma * dot N P.p_w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (Real.sqrt (N : ℝ) * proj_V N phi P.p_w s)
      = eta_w * dot N P.p_w (phi s) / ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (ka * force_pi sig_pi rho Delta R_act)
      = eta_pi * ka * rho * Delta * R_act
          / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (((1 - eta_mu) ^ n * b_mu + proj_V M psi P.p_mu s)
        - proj_V M psi P.p_pi s
      = (1 - eta_mu) ^ n * b_mu
          + proj_V M psi (fun j => P.p_mu j - P.p_pi j) s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination s
      (fun y1 => dot N P.p_w (phi y1))
      (fun y1 y2 => y2 + proj_V N phi P.p_w y1)
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · unfold proj_V
    have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
    have hdenN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hsqrtN
    have hcancel : Real.sqrt (N : ℝ) * ((Real.sqrt (N : ℝ))⁻¹ * dot N P.p_w (phi s))
        = dot N P.p_w (phi s) := by
      rw [← mul_assoc, mul_inv_cancel₀ hsqrtN, one_mul]
    rw [hcancel]
    field_simp [hdenN]
  · unfold force_pi
    have hsqrtM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM)
    have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
    have hdenM : (B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hB hsqrtM) hspi2
    field_simp [hdenM, hspi2]
    ring
  · unfold proj_V
    rw [dot_sub_l M P.p_mu P.p_pi (psi s)]
    ring
end V0135Cert
