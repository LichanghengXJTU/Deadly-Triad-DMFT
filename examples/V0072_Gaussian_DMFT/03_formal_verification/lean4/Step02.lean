import DMFTFoundations

noncomputable section

namespace V0072Cert

open DMFTFoundations

theorem v0072_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (eta_w eta_pi sig_pi gamma kc ka rho Delta phi_val psi_val R_act : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ)
    (hsigpi : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 =>
       dirac_eval (t2 y1) (fun y2 =>
         dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (dot N w_R (phi s) + gamma * dot N w (phi s_next) - dot N w (phi s) =
      dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (ka * force_pi sig_pi rho Delta R_act * psi_val) =
      eta_pi * (ka * rho * Delta * R_act * psi_val) *
        (1 / sig_pi ^ 2) / ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (kc * rho * Delta * phi_val) =
      eta_w * kc * rho * Delta * phi_val /
        ((B : ℝ) * Real.sqrt (N : ℝ))) := by
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrtNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNposR
  have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hMposR
  have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsqrtNpos
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsqrtMpos
  have hdenN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hBposR) hsqrtNne
  have hdenM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hBposR) hsqrtMne
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
  constructor
  · have hDirac := eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ) t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    simpa [dirac_eval] using hDirac
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · calc
      dot N w_R (phi s) + gamma * dot N w (phi s_next) - dot N w (phi s)
          = (dot N w_R (phi s) - dot N w (phi s)) + gamma * dot N w (phi s_next) := by ring
      _ = dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next) := by
          rw [← dot_sub_l N w_R w (phi s)]
  constructor
  · rw [force_pi]
    field_simp [hsigpi, hsig2, hdenM]
    ring
  · field_simp [hdenN]
    ring

end V0072Cert
