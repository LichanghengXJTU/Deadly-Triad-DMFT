import DMFTFoundations

noncomputable section

namespace V0063Cert

open DMFTFoundations

theorem v0063_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi sig_mu tau xi : ℝ)
    (phi : ℕ → Vec)
    (P : Param4)
    (w_R : Vec)
    (s s_next : ℕ)
    (rho Delta R_act eta_n etaw etapi etaf : ℝ)
    (psi_s psi_next i_next x_s : ℝ)
    (sB : ℝ)
    (hB_sq : (B : ℝ) = sB ^ 2)
    (hsB : sB ≠ 0)
    (hsqrtN : Real.sqrt (N : ℝ) ≠ 0)
    (hsqrtM : Real.sqrt (M : ℝ) ≠ 0)
    (hsigpi : sig_pi ≠ 0) :
    (dirac_eval s (fun y1 : ℕ =>
        dirac_eval (y1 + 1) (fun y2 : ℕ => (y1 : ℝ) + 2 * (y2 : ℝ)))
      = (s : ℝ) + 2 * ((s + 1 : ℕ) : ℝ)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next -
        proj_V N phi P.p4_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p4_w j) (phi s) +
          gamma * dot N P.p4_w (phi s_next))) ∧
    (etaw / (sB * Real.sqrt (N : ℝ)) =
        sB * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ)))) ∧
    ((1 + x_s / 2) * force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act *
          (1 / sig_pi ^ 2 + x_s / (2 * sig_pi ^ 2))) ∧
    (i_next + gamma * rho *
          (1 + eta_n * psi_s / Real.sqrt (M : ℝ)) -
        (1 + eta_n * psi_next / Real.sqrt (M : ℝ))
      = i_next - 1 + gamma * rho +
          gamma * rho * eta_n * psi_s / Real.sqrt (M : ℝ) -
          eta_n * psi_next / Real.sqrt (M : ℝ)) ∧
    (((B : ℝ) * Real.sqrt (M : ℝ)) *
        (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) = etapi) ∧
    (((B : ℝ) * Real.sqrt (M : ℝ)) *
        (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) = etaf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination s (fun y : ℕ => y + 1)
      (fun a b => (a : ℝ) + 2 * (b : ℝ))
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
  · have hsB_sq : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
    have hsB_sqrtN : sB * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB hsqrtN
    have hden_sq : sB ^ 2 * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB_sq hsqrtN
    rw [hB_sq]
    field_simp [hsB_sqrtN, hden_sq]
    ring
  · have hsigpi_sq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    have hden2 : (2 : ℝ) * sig_pi ^ 2 ≠ 0 := mul_ne_zero htwo hsigpi_sq
    unfold force_pi
    field_simp [hsigpi_sq, hden2, htwo]
    ring
  · ring
  · have hBne : (B : ℝ) ≠ 0 := by
      rw [hB_sq]
      exact pow_ne_zero 2 hsB
    have hden : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsqrtM
    field_simp [hden]
  · have hBne : (B : ℝ) ≠ 0 := by
      rw [hB_sq]
      exact pow_ne_zero 2 hsB
    have hden : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsqrtM
    field_simp [hden]

end V0063Cert

end
