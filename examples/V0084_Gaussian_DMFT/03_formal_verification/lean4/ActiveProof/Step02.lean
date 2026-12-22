import DMFTFoundations

noncomputable section

namespace V0084Cert

open DMFTFoundations

theorem v0084_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (eta_w eta_pi sig_pi gamma : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act : ℝ)
    (Y1 Y2 Y3 : Type*) (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (hsig : sig_pi ≠ 0) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 (t2 t1))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    (sig_pi ^ 2 * force_pi sig_pi rho Delta R_act = rho * Delta * R_act)
    ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (1 * rho * Delta * dot N w (phi s))
      = eta_w * rho * Delta * dot N w (phi s) / ((B : ℝ) * Real.sqrt (N : ℝ)))
    ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * force_pi sig_pi rho Delta R_act
      = (eta_pi * rho * Delta * R_act / ((B : ℝ) * Real.sqrt (M : ℝ))) / (sig_pi ^ 2)) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
        = G t1 (t2 t1) (t3 (t2 t1)) := by
    calc
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
              exact eq06_dirac_embedding_elimination t1 t2
                (fun y1 y2 => dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 (t2 t1)) := by
              rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hsq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  have hforce_cancel :
      sig_pi ^ 2 * force_pi sig_pi rho Delta R_act = rho * Delta * R_act := by
    unfold force_pi
    rw [div_eq_mul_inv]
    calc
      sig_pi ^ 2 * (rho * Delta * R_act * (sig_pi ^ 2)⁻¹)
          = (sig_pi ^ 2 * (sig_pi ^ 2)⁻¹) * (rho * Delta * R_act) := by ring
      _ = 1 * (rho * Delta * R_act) := by rw [mul_inv_cancel₀ hsq]
      _ = rho * Delta * R_act := by rw [one_mul]
  refine ⟨hdirac, htd, hforce_cancel, ?_, ?_⟩
  · simp only [div_eq_mul_inv]
    ring
  · unfold force_pi
    simp only [div_eq_mul_inv]
    ring

end V0084Cert
