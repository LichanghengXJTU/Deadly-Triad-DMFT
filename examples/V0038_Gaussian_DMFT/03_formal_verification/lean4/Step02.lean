import DMFTFoundations

noncomputable section

namespace V0038Cert

open DMFTFoundations

theorem v0038_step02_dirac_embedding_and_td_decomp
    (M N B : ℕ) (hM : 0 < M) (hN : 0 < N) (hB : 0 < B)
    (gamma etaw etapi etaf ka b_mu a_val iprime rho Delta sig_pi phis psiS psiSp : ℝ)
    (w w_R : Vec) (phi : ℕ → Vec) (s s_next : ℕ)
    (theta_pi theta_mu eta_n : Vec) (psi_s psi_sp : Vec)
    (hsigpi : sig_pi ≠ 0) :
    (dirac_eval s (fun y1 => dirac_eval s_next (fun y2 =>
        proj_V N phi w_R y1 + gamma * proj_V N phi w y2 - proj_V N phi w y1))
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    ((Real.sqrt (B : ℝ) * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
          ((1 + dot M eta_n psi_s / Real.sqrt (M : ℝ)) * rho * Delta) * phis /
        Real.sqrt (B : ℝ)
      + (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (ka * force_pi sig_pi rho Delta
            (a_val - dot M theta_pi psi_s / Real.sqrt (M : ℝ))) * psiS
      + (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (iprime + gamma * rho *
              (1 + dot M eta_n psi_s / Real.sqrt (M : ℝ)) -
            (1 + dot M eta_n psi_sp / Real.sqrt (M : ℝ))) * psiSp
      =
      etaw * (1 + dot M eta_n psi_s / Real.sqrt (M : ℝ)) * rho * Delta * phis /
          ((B : ℝ) * Real.sqrt (N : ℝ))
      + etapi * ka * force_pi sig_pi rho Delta
          (a_val - dot M theta_pi psi_s / Real.sqrt (M : ℝ)) * psiS /
          ((B : ℝ) * Real.sqrt (M : ℝ))
      + etaf *
          (iprime + gamma * rho *
              (1 + dot M eta_n psi_s / Real.sqrt (M : ℝ)) -
            (1 + dot M eta_n psi_sp / Real.sqrt (M : ℝ))) * psiSp /
          ((B : ℝ) * Real.sqrt (M : ℝ)))
    ∧
    (b_mu + (dot M theta_mu psi_s - dot M theta_pi psi_s) / Real.sqrt (M : ℝ)
      = b_mu + dot M (fun j => theta_mu j - theta_pi j) psi_s / Real.sqrt (M : ℝ)) := by
  have hDirac :
      dirac_eval s (fun y1 => dirac_eval s_next (fun y2 =>
          proj_V N phi w_R y1 + gamma * proj_V N phi w y2 - proj_V N phi w y1))
        = proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s := by
    exact eq06_dirac_embedding_elimination s (fun _ : ℕ => s_next)
      (fun y1 y2 => proj_V N phi w_R y1 + gamma * proj_V N phi w y2 - proj_V N phi w y1)
  have hTD := eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hMain := hDirac.trans hTD
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBreal : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNreal)
  have hMsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMreal)
  have hBsqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hBreal)
  have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hBreal
  have hBsqrtN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB_ne hNsqrt_ne
  have hBsqrtM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB_ne hMsqrt_ne
  have hsigpi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
  refine ⟨hMain, ?_, ?_⟩
  · unfold force_pi
    field_simp [hB_ne, hBsqrt_ne, hNsqrt_ne, hMsqrt_ne, hBsqrtN_ne, hBsqrtM_ne, hsigpi, hsigpi2] <;> ring
  · exact congrArg (fun x => b_mu + x / Real.sqrt (M : ℝ))
      (dot_sub_l M theta_mu theta_pi psi_s).symm

end V0038Cert
