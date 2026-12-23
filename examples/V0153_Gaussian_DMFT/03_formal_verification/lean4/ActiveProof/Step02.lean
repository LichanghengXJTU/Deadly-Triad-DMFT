import DMFTFoundations

noncomputable section

namespace V0153Cert

open DMFTFoundations

theorem v0153_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (sig_pi rho Delta R_act gamma eta_w eta_f : ℝ)
    (feta psi_s psi_s' etaN indicator : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ ((Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) +
          eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
        (Real.sqrt (B : ℝ) + 1) * eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    ∧ ((sig_pi ^ 2 + 1) * (force_pi sig_pi rho Delta R_act * feta * psi_s') =
        (force_pi sig_pi rho Delta R_act * feta * psi_s') * sig_pi ^ 2 +
          force_pi sig_pi rho Delta R_act * feta * psi_s')
    ∧ (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)) * (B : ℝ) * psi_s' *
          (indicator + gamma * rho *
              (1 + etaN * psi_s / Real.sqrt (M : ℝ)) -
            (1 + etaN * psi_s' / Real.sqrt (M : ℝ))) =
        eta_f / Real.sqrt (M : ℝ) * psi_s' *
          ((gamma * rho - 1) + indicator +
            (gamma * rho * etaN * psi_s - etaN * psi_s') /
              Real.sqrt (M : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hBpos3 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne3 : (B : ℝ) ≠ 0 := ne_of_gt hBpos3
    have hNpos3 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNsqrt3 : Real.sqrt (N : ℝ) ≠ 0 := by
      exact ne_of_gt (Real.sqrt_pos.mpr hNpos3)
    field_simp [hBne3, hNsqrt3]
    ring
  · have hpi_scale : ∀ X : ℝ, (sig_pi ^ 2 + 1) * (X * feta * psi_s') =
          (X * feta * psi_s') * sig_pi ^ 2 + X * feta * psi_s' := by
      intro X
      ring
    exact hpi_scale (force_pi sig_pi rho Delta R_act)
  · have hBpos5 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne5 : (B : ℝ) ≠ 0 := ne_of_gt hBpos5
    have hMpos5 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hMsqrt5 : Real.sqrt (M : ℝ) ≠ 0 := by
      exact ne_of_gt (Real.sqrt_pos.mpr hMpos5)
    have h_scale : eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)) * (B : ℝ) =
          eta_f / Real.sqrt (M : ℝ) := by
      field_simp [hBne5, hMsqrt5]
      ring
    have hE_eq_F :
          indicator + gamma * rho * (1 + etaN * psi_s / Real.sqrt (M : ℝ)) -
            (1 + etaN * psi_s' / Real.sqrt (M : ℝ)) =
          (gamma * rho - 1) + indicator +
            (gamma * rho * etaN * psi_s - etaN * psi_s') / Real.sqrt (M : ℝ) := by
      field_simp [hMsqrt5]
      ring
    calc
      eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)) * (B : ℝ) * psi_s' *
          (indicator + gamma * rho * (1 + etaN * psi_s / Real.sqrt (M : ℝ)) -
            (1 + etaN * psi_s' / Real.sqrt (M : ℝ)))
        = (eta_f / Real.sqrt (M : ℝ)) * psi_s' *
          (indicator + gamma * rho * (1 + etaN * psi_s / Real.sqrt (M : ℝ)) -
            (1 + etaN * psi_s' / Real.sqrt (M : ℝ))) := by
            rw [h_scale]
        _ = eta_f / Real.sqrt (M : ℝ) * psi_s' *
          ((gamma * rho - 1) + indicator +
            (gamma * rho * etaN * psi_s - etaN * psi_s') / Real.sqrt (M : ℝ)) := by
            rw [hE_eq_F]

end V0153Cert

end
