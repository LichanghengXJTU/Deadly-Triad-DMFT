import DMFTFoundations

noncomputable section

namespace V0211Cert

open DMFTFoundations

theorem v0211_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi gamma eta_w eta_pi eta_f : ℝ)
    (phi psi : ℕ → Vec)
    (P : Param4)
    (w_R : Vec)
    (s s_next : ℕ)
    (rho Delta R_act iSrc : ℝ)
    (hB : 0 < B) (hN : 0 < N) (hM : 0 < M)
    (hsigpi : sig_pi ≠ 0) :
    (dirac_eval s (fun s1 =>
      dirac_eval s_next (fun s2 =>
        dot M P.p4_aux (psi s1) + dot M P.p4_aux (psi s2)))
      = dot M P.p4_aux (psi s) + dot M P.p4_aux (psi s_next)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next - proj_V N phi P.p4_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p4_w j) (phi s)
          + gamma * dot N P.p4_w (phi s_next))) ∧
    (∀ j, (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (rho * Delta * (1 + dot M P.p4_aux (psi s) / Real.sqrt (M : ℝ)) * phi s j)
        = eta_w *
          (rho * Delta * (1 + dot M P.p4_aux (psi s) / Real.sqrt (M : ℝ)) * phi s j) /
          ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi rho Delta R_act
      = eta_pi * rho * Delta * R_act /
          (((B : ℝ) * Real.sqrt (M : ℝ)) * sig_pi ^ 2)) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (iSrc
          + gamma * rho * (1 + dot M P.p4_aux (psi s) / Real.sqrt (M : ℝ))
          - (1 + dot M P.p4_aux (psi s_next) / Real.sqrt (M : ℝ)))
      = eta_f *
          (iSrc
            + gamma * rho * (1 + dot M P.p4_aux (psi s) / Real.sqrt (M : ℝ))
            - (1 + dot M P.p4_aux (psi s_next) / Real.sqrt (M : ℝ))) /
          ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNposR
  have hsMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMposR
  have hsNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsNpos
  have hsMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsMpos
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
  have hBsNne : ((B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 := mul_ne_zero hBne hsNne
  have hBsMne : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 := mul_ne_zero hBne hsMne
  have hBsMsig2ne : (((B : ℝ) * Real.sqrt (M : ℝ)) * sig_pi ^ 2) ≠ 0 :=
    mul_ne_zero hBsMne hsig2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ)
      s (fun _ : ℕ => s_next)
      (fun s1 s2 : ℕ => dot M P.p4_aux (psi s1) + dot M P.p4_aux (psi s2))
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
  · intro j
    exact div_mul_eq_mul_div (a := eta_w) (b := ((B : ℝ) * Real.sqrt (N : ℝ)))
      (c := rho * Delta * (1 + dot M P.p4_aux (psi s) / Real.sqrt (M : ℝ)) * phi s j)
  · dsimp only [force_pi]
    field_simp [hBsMne, hsig2, hBsMsig2ne]
    ring
  · exact div_mul_eq_mul_div (a := eta_f) (b := ((B : ℝ) * Real.sqrt (M : ℝ)))
      (c := iSrc + gamma * rho * (1 + dot M P.p4_aux (psi s) / Real.sqrt (M : ℝ))
            - (1 + dot M P.p4_aux (psi s_next) / Real.sqrt (M : ℝ)))

end V0211Cert
