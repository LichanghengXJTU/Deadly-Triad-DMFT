import DMFTFoundations

noncomputable section

namespace V0260Cert

open DMFTFoundations

theorem v0260_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hB : 0 < B)
    (P : Param4) (gamma sig_pi : ℝ)
    (phi psi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (r rho Delta R_act : ℝ)
    (eta_w eta_pi eta_f Fw Fpi Feta psiNext : ℝ) :
    (dirac_eval P.p4_w (fun w0 =>
      dirac_eval P.p4_pi (fun pi0 =>
        dirac_eval P.p4_mu (fun mu0 =>
          dirac_eval P.p4_aux (fun eta0 =>
            dot N w0 (phi s)
              + dot M (fun j => mu0 j - pi0 j) (psi s)
              + dot M eta0 (psi s_next)))))
      = dot N P.p4_w (phi s)
        + dot M (fun j => P.p4_mu j - P.p4_pi j) (psi s)
        + dot M P.p4_aux (psi s_next))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s)
          + gamma * dot N w (phi s_next)))
    ∧
    (r + (gamma * proj_V N phi w s_next - proj_V N phi w s) =
      r + (Real.sqrt (N : ℝ))⁻¹ *
        (gamma * dot N w (phi s_next) - dot N w (phi s)))
    ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * (R_act * (1 / sig_pi ^ 2)))
    ∧
    ((((Real.sqrt (B : ℝ) *
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) /
            Real.sqrt (B : ℝ)) * Fw)
      + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * Fpi
      + (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * Feta * psiNext
      =
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fw
      + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * Fpi
      + (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * Feta * psiNext) := by
  constructor
  · rfl
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · unfold proj_V
        ring
      · constructor
        · unfold force_pi
          simp only [div_eq_mul_inv, one_div]
          ring
        · have hBpos : (0 : ℝ) < (B : ℝ) := by
            exact_mod_cast hB
          have hsqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := by
            intro h
            have hsq : (Real.sqrt (B : ℝ)) ^ 2 = (B : ℝ) :=
              Real.sq_sqrt (le_of_lt hBpos)
            rw [h] at hsq
            norm_num at hsq
            linarith
          have hcancel :
              ((Real.sqrt (B : ℝ) *
                  (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) /
                    Real.sqrt (B : ℝ)) =
                eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) := by
            let X : ℝ := eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))
            change (Real.sqrt (B : ℝ) * X) / Real.sqrt (B : ℝ) = X
            calc
              (Real.sqrt (B : ℝ) * X) / Real.sqrt (B : ℝ)
                  = (Real.sqrt (B : ℝ) * X) * (Real.sqrt (B : ℝ))⁻¹ := by
                      rw [div_eq_mul_inv]
              _ = X * (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ))⁻¹) := by
                      ring
              _ = X * 1 := by
                      rw [mul_inv_cancel₀ hsqrt_ne]
              _ = X := by
                      rw [mul_one]
          simpa only [hcancel]

end V0260Cert
