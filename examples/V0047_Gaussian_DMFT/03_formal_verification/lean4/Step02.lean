import DMFTFoundations

noncomputable section

namespace V0047Cert

open DMFTFoundations

theorem v0047_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (P : Param3)
    (gamma sig_pi eta_w eta_pi k_c rho Delta R_act : ℝ)
    (phi psi : ℕ → Vec) (w_R : Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hsN : Real.sqrt (N : ℝ) ≠ 0)
    (hsM : Real.sqrt (M : ℝ) ≠ 0)
    (hsig : sig_pi ≠ 0) :
    (dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) +
            gamma * dot N P.p_w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (k_c * rho * Delta) +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          force_pi sig_pi rho Delta R_act
      = eta_w * k_c * rho * Delta / ((B : ℝ) * Real.sqrt (N : ℝ)) +
          eta_pi * rho * Delta * R_act /
            ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (dot M
        (fun j =>
          (eta_pi * force_pi sig_pi rho Delta R_act /
              ((B : ℝ) * Real.sqrt (M : ℝ))) * psi s j)
        P.p_pi
      = (eta_pi * force_pi sig_pi rho Delta R_act /
            ((B : ℝ) * Real.sqrt (M : ℝ))) * dot M (psi s) P.p_pi) := by
  constructor
  · rw [eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ) t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))]
    rfl
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
    · constructor
      · have hBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hsN
        have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hsM
        have hsig2 : sig_pi ^ 2 ≠ 0 := by
          rw [pow_two]
          exact mul_ne_zero hsig hsig
        have hBM2 : (B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2 ≠ 0 :=
          mul_ne_zero hBM hsig2
        unfold force_pi
        field_simp [hBN, hBM, hsig2, hBM2]
        ring
      · exact dot_scale_l M
          (eta_pi * force_pi sig_pi rho Delta R_act /
            ((B : ℝ) * Real.sqrt (M : ℝ)))
          (psi s) P.p_pi

end V0047Cert

end
