import DMFTFoundations

noncomputable section

namespace V0122Cert

open DMFTFoundations

theorem v0122_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi gamma eta_w eta_pi eta_f kc Delta R_act ibase rho k_f k_fp : ℝ)
    (phi : ℕ → Vec)
    (psi psi_prime : Vec)
    (w w_R : Vec)
    (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ)
    (hB : 0 < B) :
    dirac_eval t1
      (fun x => dirac_eval (t2 x)
        (fun y => dirac_eval (t3 x y) (fun z => G x y z))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    ((fun j => k_f * force_pi sig_pi rho Delta R_act * psi j) =
      (fun j => (rho * k_f * Delta * R_act / sig_pi ^ 2) * psi j)) ∧
    ((B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * kc * Delta) =
      eta_w * (rho * kc * Delta) / Real.sqrt (N : ℝ)) ∧
    ((B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (k_f * force_pi sig_pi rho Delta R_act) =
      eta_pi * (k_f * force_pi sig_pi rho Delta R_act) / Real.sqrt (M : ℝ)) ∧
    ((B : ℝ) * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (ibase + gamma * rho * k_f - k_fp) =
      eta_f * (ibase + gamma * rho * k_f - k_fp) / Real.sqrt (M : ℝ)) ∧
    ((fun j => (ibase + gamma * rho * k_f - k_fp) * psi_prime j) =
      (fun j => (gamma * rho * k_f) * psi_prime j + (ibase - k_fp) * psi_prime j)) := by
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hcancel_div (a x : ℝ) :
      (B : ℝ) * (a / ((B : ℝ) * x)) = a / x := by
    calc
      (B : ℝ) * (a / ((B : ℝ) * x))
          = (B : ℝ) * (a * ((B : ℝ) * x)⁻¹) := by rw [div_eq_mul_inv]
      _ = (B : ℝ) * (a * (x⁻¹ * (B : ℝ)⁻¹)) := by rw [mul_inv_rev]
      _ = ((B : ℝ) * (B : ℝ)⁻¹) * (a * x⁻¹) := by ring
      _ = a * x⁻¹ := by rw [mul_inv_cancel₀ hBne, one_mul]
      _ = a / x := by rw [div_eq_mul_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change dirac_eval (t2 t1) (fun y => dirac_eval (t3 t1 y) (fun z => G t1 y z)) = G t1 (t2 t1) (t3 t1 (t2 t1))
    exact eq06_dirac_embedding_elimination (t2 t1) (fun y => t3 t1 y) (fun y z => G t1 y z)
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · funext j
    unfold force_pi
    simp only [div_eq_mul_inv]
    ring
  · calc
      (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (rho * kc * Delta)
          = (eta_w / Real.sqrt (N : ℝ)) * (rho * kc * Delta) := by
              rw [hcancel_div eta_w (Real.sqrt (N : ℝ))]
      _ = eta_w * (rho * kc * Delta) / Real.sqrt (N : ℝ) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              ring
  · calc
      (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (k_f * force_pi sig_pi rho Delta R_act)
          = (eta_pi / Real.sqrt (M : ℝ)) *
              (k_f * force_pi sig_pi rho Delta R_act) := by
              rw [hcancel_div eta_pi (Real.sqrt (M : ℝ))]
      _ = eta_pi * (k_f * force_pi sig_pi rho Delta R_act) /
            Real.sqrt (M : ℝ) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              ring
  · calc
      (B : ℝ) * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (ibase + gamma * rho * k_f - k_fp)
          = (eta_f / Real.sqrt (M : ℝ)) *
              (ibase + gamma * rho * k_f - k_fp) := by
              rw [hcancel_div eta_f (Real.sqrt (M : ℝ))]
      _ = eta_f * (ibase + gamma * rho * k_f - k_fp) /
            Real.sqrt (M : ℝ) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              ring
  · funext j
    ring

end V0122Cert
