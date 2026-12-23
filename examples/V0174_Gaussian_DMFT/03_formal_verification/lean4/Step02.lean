import DMFTFoundations

noncomputable section

namespace V0174Cert

open DMFTFoundations

theorem v0174_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi gamma eta_w eta_pi eta_mu : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (tΔ tτ : ℝ) (sx : ℕ) (H : ℝ → ℝ → ℕ → ℝ)
    (rho Delta R_act phi_val psi_val : ℝ)
    (theta_pi theta_mu : ℝ)
    (FwVec FpiVec : ℕ → ℝ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B) :
    (dirac_eval tΔ (fun Δv => dirac_eval tτ (fun τv => dirac_eval sx (fun xv => H Δv τv xv))) = H tΔ tτ sx) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act * psi_val =
      rho * Delta * (R_act / (sig_pi ^ 2)) * psi_val) ∧
    (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) =
      (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) / Real.sqrt (B : ℝ)) ∧
    (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)) =
      (eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))) / Real.sqrt (B : ℝ)) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * ((B : ℝ) * (rho * Delta * phi_val)) =
      ((eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) / Real.sqrt (B : ℝ)) *
        ((B : ℝ) * (rho * Delta * phi_val))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((B : ℝ) * (rho * Delta * (R_act / (sig_pi ^ 2)) * psi_val)) =
      ((eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))) / Real.sqrt (B : ℝ)) *
        ((B : ℝ) * (force_pi sig_pi rho Delta R_act * psi_val))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumN B FwVec =
      sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * FwVec b)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B FpiVec =
      sumN B (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * FpiVec b)) ∧
    (eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu) := by
  have hDirac1 :
      dirac_eval tΔ (fun Δv =>
        dirac_eval tτ (fun τv =>
          dirac_eval sx (fun xv => H Δv τv xv))) =
        dirac_eval sx (fun xv => H tΔ tτ xv) := by
    exact eq06_dirac_embedding_elimination tΔ (fun _ : ℝ => tτ)
      (fun Δv τv => dirac_eval sx (fun xv => H Δv τv xv))
  have hDirac2 :
      dirac_eval sx (fun xv => H tΔ tτ xv) = H tΔ tτ sx := by
    exact eq06_dirac_embedding_elimination sx (fun _ : ℕ => ())
      (fun xv _ => H tΔ tτ xv)
  have hDirac := hDirac1.trans hDirac2
  have hTD :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hFpi :
      force_pi sig_pi rho Delta R_act * psi_val =
        rho * Delta * (R_act / (sig_pi ^ 2)) * psi_val := by
    unfold force_pi
    ring
  have hBsq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt (Nat.cast_nonneg B)
  have hdenN :
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (B : ℝ) =
        (B : ℝ) * Real.sqrt (N : ℝ) := by
    calc
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (B : ℝ)
          = Real.sqrt (B : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by ring
      _ = (B : ℝ) * Real.sqrt (N : ℝ) := by rw [hBsq]
  have hdenM :
      (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) * Real.sqrt (B : ℝ) =
        (B : ℝ) * Real.sqrt (M : ℝ) := by
    calc
      (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) * Real.sqrt (B : ℝ)
          = Real.sqrt (B : ℝ) ^ 2 * Real.sqrt (M : ℝ) := by ring
      _ = (B : ℝ) * Real.sqrt (M : ℝ) := by rw [hBsq]
  have hcw :
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) =
        (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) / Real.sqrt (B : ℝ) := by
    calc
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))
          = eta_w / ((Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (B : ℝ)) := by
            rw [← hdenN]
      _ = (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) / Real.sqrt (B : ℝ) := by
            rw [div_div]
  have hcpi :
      eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)) =
        (eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))) / Real.sqrt (B : ℝ) := by
    calc
      eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))
          = eta_pi / ((Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) * Real.sqrt (B : ℝ)) := by
            rw [← hdenM]
      _ = (eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))) / Real.sqrt (B : ℝ) := by
            rw [div_div]
  have hUpdateW :
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * ((B : ℝ) * (rho * Delta * phi_val)) =
        ((eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) / Real.sqrt (B : ℝ)) *
          ((B : ℝ) * (rho * Delta * phi_val)) := by
    rw [hcw]
  have hUpdatePi :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((B : ℝ) * (rho * Delta * (R_act / (sig_pi ^ 2)) * psi_val)) =
        ((eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))) / Real.sqrt (B : ℝ)) *
          ((B : ℝ) * (force_pi sig_pi rho Delta R_act * psi_val)) := by
    rw [hcpi, hFpi]
  have hSumW :
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumN B FwVec =
        sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * FwVec b) := by
    exact (sumN_scale_l B (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) FwVec).symm
  have hSumPi :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B FpiVec =
        sumN B (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * FpiVec b) := by
    exact (sumN_scale_l B (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) FpiVec).symm
  have hTheta :
      eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu := by
    ring
  exact ⟨hDirac, hTD, hFpi, hcw, hcpi, hUpdateW, hUpdatePi, hSumW, hSumPi, hTheta⟩

end V0174Cert
