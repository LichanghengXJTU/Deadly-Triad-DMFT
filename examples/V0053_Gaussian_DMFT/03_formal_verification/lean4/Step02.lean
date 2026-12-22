import DMFTFoundations

noncomputable section

namespace V0053Cert

open DMFTFoundations

theorem v0053_step02_dirac_embedding_and_td_decomp
    (Y1 Y2 Y3 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (gamma : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (eta_w eta_pi : ℝ)
    (fstar k0 rho Delta phi_val R_act : ℝ)
    (sig_pi : ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hB0 : (0 : ℝ) ≤ (B : ℝ))
    (hsB : Real.sqrt (B : ℝ) ≠ 0)
    (hsN : Real.sqrt (N : ℝ) ≠ 0)
    (hsM : Real.sqrt (M : ℝ) ≠ 0)
    (hspi : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s) +
              gamma * dot N w (phi s_next))) ∧
    (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
        = eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (fstar * rho * Delta * phi_val)
        = eta_w * fstar * rho * Delta * phi_val /
            ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (k0 * rho * Delta * (R_act / sig_pi ^ 2))
        = eta_pi * k0 * (force_pi sig_pi rho Delta R_act) /
            ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  constructor
  · rw [eq06_dirac_embedding_elimination (Y1 := Y1) (Y2 := Y2) t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))]
    rfl
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · have hden1 : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hsN
        have hden2 : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB hsN
        have hBsqPow : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt hB0
        field_simp [hden1, hden2]
        ring_nf
        rw [hBsqPow]
        ring
      · constructor
        · ring
        · dsimp [force_pi]
          ring

end V0053Cert
