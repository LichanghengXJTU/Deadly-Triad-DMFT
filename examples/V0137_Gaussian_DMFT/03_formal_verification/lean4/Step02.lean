import DMFTFoundations

noncomputable section

namespace V0137Cert
open DMFTFoundations

theorem v0137_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (eta_w eta_pi eta_mu gamma k_c rho Delta R_act sig_pi psi_s : ℝ)
    (phi psi : ℕ → Vec) (w w_R theta_pi theta_mu : Vec)
    (s s_next : ℕ)
    (n : ℕ) (b_mu a_obs sig_mu xi : ℝ)
    (s0 a0 sp0 : ℕ) (R0 D0 : ℝ)
    (G : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hN : Real.sqrt (N : ℝ) ≠ 0)
    (hM : Real.sqrt (M : ℝ) ≠ 0)
    (hres : sig_mu * xi =
      a_obs - ((1 - eta_mu) ^ n * b_mu + proj_V M psi theta_mu s))
    : (dirac_eval s0 (fun s1 =>
          dirac_eval a0 (fun a1 =>
            dirac_eval sp0 (fun sp1 =>
              dirac_eval R0 (fun R1 =>
                dirac_eval D0 (fun D1 => G s1 a1 sp1 R1 D1)))))
        = G s0 a0 sp0 R0 D0)
      ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
          (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s) +
              gamma * dot N w (phi s_next)))
      ∧ (Real.sqrt (B : ℝ) *
              (Real.sqrt (B : ℝ) *
                (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
              (k_c * rho * Delta * psi_s) +
            (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              (force_pi sig_pi rho Delta R_act * psi_s)
          = eta_w * (k_c * rho * Delta * psi_s) / Real.sqrt (N : ℝ) +
              eta_pi * (force_pi sig_pi rho Delta R_act * psi_s) /
                Real.sqrt (M : ℝ))
      ∧ (a_obs - proj_V M psi theta_pi s =
          (((1 - eta_mu) ^ n * b_mu + proj_V M psi theta_mu s) -
              proj_V M psi theta_pi s) + sig_mu * xi) := by
  constructor
  · simp only [dirac_eval]
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · have hBnonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        have hNden : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hN
        have hMden : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hM
        have hterm_w :
            Real.sqrt (B : ℝ) *
                (Real.sqrt (B : ℝ) *
                  (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
                (k_c * rho * Delta * psi_s)
              = eta_w * (k_c * rho * Delta * psi_s) /
                  Real.sqrt (N : ℝ) := by
          rw [← mul_assoc (Real.sqrt (B : ℝ)) (Real.sqrt (B : ℝ))
            (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))]
          rw [Real.mul_self_sqrt hBnonneg]
          field_simp [hB, hN, hNden] <;> ring
        have hterm_pi :
            (B : ℝ) *
                (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
                (force_pi sig_pi rho Delta R_act * psi_s)
              = eta_pi * (force_pi sig_pi rho Delta R_act * psi_s) /
                  Real.sqrt (M : ℝ) := by
          field_simp [hB, hM, hMden] <;> ring
        rw [hterm_w, hterm_pi]
      · rw [hres]
        ring
end V0137Cert
