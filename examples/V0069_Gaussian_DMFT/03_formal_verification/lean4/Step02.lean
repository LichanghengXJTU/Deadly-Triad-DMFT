import DMFTFoundations

noncomputable section

namespace V0069Cert

open DMFTFoundations

theorem v0069_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eps sig_pi rho Delta R_act L_const eta_pi : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu : Vec)
    (s s_next : ℕ)
    (hN : (0 : ℝ) < (N : ℝ))
    (hM : (0 : ℝ) < (M : ℝ))
    (hB : (0 : ℝ) < (B : ℝ))
    (hsig : sig_pi ≠ 0)
    (hL : 0 < L_const)
    (hrho : rho = L_const / ((1 - eps) * L_const + eps))
    (heps : eps = (1 : ℝ) / 4) :
    (dirac_eval s
      (fun y1 : ℕ =>
        dirac_eval (s_next + y1)
          (fun y2 : ℕ =>
            dirac_eval (s + y2)
              (fun y3 : ℕ => (y1 : ℝ) + (y2 : ℝ) + (y3 : ℝ))))
      = (s : ℝ) + ((s_next + s : ℕ) : ℝ) +
          ((s + (s_next + s) : ℕ) : ℝ)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (dot M (fun j => theta_mu j - theta_pi j) (psi s) =
      dot M theta_mu (psi s) - dot M theta_pi (psi s)) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    (sumN B (fun b : ℕ =>
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (force_pi sig_pi rho Delta R_act *
            dot M (fun j => theta_mu j - theta_pi j) (psi (s + b)))) =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        sumN B (fun b : ℕ =>
          force_pi sig_pi rho Delta R_act *
            dot M (fun j => theta_mu j - theta_pi j) (psi (s + b)))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * force_pi sig_pi rho Delta R_act =
      (eta_pi / (B : ℝ)) * (force_pi sig_pi rho Delta R_act / Real.sqrt (M : ℝ))) ∧
    (0 < rho ∧ rho ≤ (1 : ℝ) / (1 - eps)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdirac := eq06_dirac_embedding_elimination
        (s : ℕ)
        (fun y1 : ℕ => s_next + y1)
        (fun (y1 y2 : ℕ) =>
          dirac_eval (s + y2)
            (fun y3 : ℕ => (y1 : ℝ) + (y2 : ℝ) + (y3 : ℝ)))
    simpa [dirac_eval] using hdirac
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact dot_sub_l M theta_mu theta_pi (psi s)
  · calc
      force_pi sig_pi rho Delta R_act
          = (rho * Delta * R_act) / sig_pi ^ 2 := rfl
      _ = (rho * Delta * R_act) * (sig_pi ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
      _ = rho * Delta * R_act * (1 / sig_pi ^ 2) := by
            rw [one_div]
  · exact sumN_scale_l B
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      (fun b : ℕ =>
        force_pi sig_pi rho Delta R_act *
          dot M (fun j => theta_mu j - theta_pi j) (psi (s + b)))
  · have hBne : (B : ℝ) ≠ 0 := ne_of_gt hB
    have hMne : Real.sqrt (M : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hM)
    have hBMne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBne hMne
    field_simp [hBne, hMne, hBMne]
  · constructor
    · rw [hrho]
      have hden : 0 < (1 - eps) * L_const + eps := by
        rw [heps]
        norm_num
        linarith
      exact div_pos hL hden
    · rw [hrho]
      rw [heps]
      have hden' : (0 : ℝ) <
          (1 - (1 / 4 : ℝ)) * L_const + (1 / 4 : ℝ) := by
        norm_num
        linarith
      have h34 : (0 : ℝ) < 1 - (1 / 4 : ℝ) := by norm_num
      rw [div_le_div_iff₀ hden' h34]
      norm_num
      linarith

end V0069Cert
