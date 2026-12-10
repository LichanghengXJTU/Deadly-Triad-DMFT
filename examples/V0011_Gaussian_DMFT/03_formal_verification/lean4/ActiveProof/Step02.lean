import DMFTFoundations

noncomputable section

namespace V0011Cert

open DMFTFoundations

theorem v0011_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (eta_w eta_mu gamma rho Delta R sig_pi ka psiVal Fw : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (i_sp f_s f_sp : ℝ)
    (h_eta_mu : eta_mu = 0)
    (hB : (B : ℝ) ≠ 0)
    (h_sig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    ((i_sp + gamma * rho * f_s - f_sp) =
      (i_sp - f_sp) + gamma * rho * f_s) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * ((B : ℝ) * Fw) =
      (eta_w / Real.sqrt (N : ℝ)) * Fw) ∧
    (ka * rho * Delta * (R / sig_pi ^ 2) * psiVal =
      (ka / sig_pi ^ 2) * rho * Delta * R * psiVal) ∧
    (eta_mu / ((B : ℝ) * Real.sqrt (M : ℝ)) = 0) := by
  constructor
  · calc
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
            simpa using eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
            simp [dirac_eval]
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · ring
  constructor
  · by_cases hN : Real.sqrt (N : ℝ) = 0
    · simp [hN]
    · field_simp [hB, hN] <;> ring
  constructor
  · have hsq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 h_sig
    field_simp [hsq] <;> ring
  · simp [h_eta_mu]

end V0011Cert
