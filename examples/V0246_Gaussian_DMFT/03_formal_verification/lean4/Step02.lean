import DMFTFoundations

noncomputable section

namespace V0246Cert

open DMFTFoundations

def step02_triple_kernel (N : ℕ) (phi psi : ℕ → Vec) (s t : ℕ)
    (w pi mu : Vec) : ℝ :=
  dot N w (phi s) + dot N pi (psi t) + dot N mu (psi s)

theorem v0246_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma sig_pi eta_w eta_pi : ℝ)
    (kc ka rho Delta R_act : ℝ)
    (phi psi : ℕ → Vec) (w w_R theta_pi theta_mu : Vec)
    (s s_next : ℕ)
    (hB : 0 < B) (hN : 0 < N) (hM : 0 < M) (hsig_pi : sig_pi ≠ 0) :
    (dirac_eval (w : Vec) (fun w' : Vec =>
      dirac_eval (theta_pi : Vec) (fun pi' : Vec =>
        dirac_eval (theta_mu : Vec) (fun mu' : Vec =>
          step02_triple_kernel N phi psi s s w' pi' mu'))) =
      step02_triple_kernel N phi psi s s w theta_pi theta_mu)
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next)))
    ∧
    (∀ j : ℕ,
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (kc * rho * Delta * phi s j) =
        (eta_w * kc * rho * Delta * phi s j) /
          ((B : ℝ) * Real.sqrt (N : ℝ)))
    ∧
    (∀ j : ℕ,
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (ka * force_pi sig_pi rho Delta R_act * psi s j) =
        (eta_pi * ka * rho * Delta * R_act * psi s j) /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2))
    ∧
    (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) := by
  have hdirac :
      dirac_eval (w : Vec) (fun w' : Vec =>
        dirac_eval (theta_pi : Vec) (fun pi' : Vec =>
          dirac_eval (theta_mu : Vec) (fun mu' : Vec =>
            step02_triple_kernel N phi psi s s w' pi' mu'))) =
        step02_triple_kernel N phi psi s s w theta_pi theta_mu := by
    unfold dirac_eval
    rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNposR).ne'
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMposR).ne'
  have hsqrtBpos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hBposR
  have hsqrtBne : Real.sqrt (B : ℝ) ≠ 0 := hsqrtBpos.ne'
  have hsqrtBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg B)
  have hcw :
      ∀ j : ℕ,
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
            (kc * rho * Delta * phi s j) =
          (eta_w * kc * rho * Delta * phi s j) /
            ((B : ℝ) * Real.sqrt (N : ℝ)) := by
    intro j
    field_simp [hBne, hsqrtNne] <;> ring
  have hcpi :
      ∀ j : ℕ,
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            (ka * force_pi sig_pi rho Delta R_act * psi s j) =
          (eta_pi * ka * rho * Delta * R_act * psi s j) /
            ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    intro j
    have hsig_pi_sq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig_pi
    unfold force_pi
    field_simp [hBne, hsqrtMne, hsig_pi_sq] <;> ring
  have hBden : (B : ℝ) * Real.sqrt (N : ℝ) =
      Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
    rw [← mul_assoc, hsqrtBmul] <;> rfl
  have hkw :
      Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
        eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
    calc
      Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
          = (Real.sqrt (B : ℝ) * eta_w) /
              ((B : ℝ) * Real.sqrt (N : ℝ)) := by
            field_simp [hBne, hsqrtNne] <;> ring
      _ = (Real.sqrt (B : ℝ) * eta_w) /
            (Real.sqrt (B : ℝ) *
              (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) := by
            rw [hBden]
      _ = eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
            field_simp [hsqrtBne, hsqrtNne] <;> ring
  exact ⟨hdirac, htd, hcw, hcpi, hkw⟩

end V0246Cert

end
