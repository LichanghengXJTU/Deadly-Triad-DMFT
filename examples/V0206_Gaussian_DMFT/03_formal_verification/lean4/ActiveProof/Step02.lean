import DMFTFoundations

noncomputable section

namespace V0206Cert

open DMFTFoundations

theorem v0206_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (phi psi : ℕ → Vec) (w w_R theta_pi theta_mu eta : Vec)
    (s s_next j : ℕ)
    (gamma eta_w eta_pi eta_f k_c rho Delta R_act i_next sig_pi b_pi b_mu : ℝ)
    (hsig_pi : sig_pi ≠ 0)
    (t0 : ℕ) (f1 f2 f3 : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval t0 (fun x0 =>
      dirac_eval (f1 x0) (fun x1 =>
        dirac_eval (f2 x1) (fun x2 =>
          dirac_eval (f3 x2) (fun x3 => G x0 x1 x2 x3))))
      = G t0 (f1 t0) (f2 (f1 t0)) (f3 (f2 (f1 t0)))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((b_mu + dot M theta_mu (psi s) / Real.sqrt (M : ℝ))
        - (b_pi + dot M theta_pi (psi s) / Real.sqrt (M : ℝ))
      = (b_mu - b_pi)
        + (dot M theta_mu (psi s) - dot M theta_pi (psi s)) / Real.sqrt (M : ℝ)) ∧
    ((B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (k_c * rho * Delta * (phi s j))
      = eta_w * (k_c * rho * Delta * (phi s j)) / Real.sqrt (N : ℝ)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) *
          force_pi sig_pi rho Delta R_act * (psi s j))
      = eta_pi *
          (1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) *
          rho * Delta * R_act * (psi s j) /
          ((B : ℝ) * Real.sqrt (M : ℝ)) / sig_pi ^ 2) ∧
    (i_next + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ))
        - (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ))
      = (i_next + gamma * rho - 1)
        + gamma * rho * dot M eta (psi s) / Real.sqrt (M : ℝ)
        - dot M eta (psi s_next) / Real.sqrt (M : ℝ)) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((i_next + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ))
            - (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ))) *
          (psi s_next j))
      = eta_f *
          (i_next + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ))
            - (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ))) *
          (psi s_next j) /
          ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hNsqrt : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hMsqrt : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig_pi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · field_simp [hMsqrt] <;> ring
  · field_simp [hBne, hNsqrt] <;> ring
  · unfold force_pi
    field_simp [hBne, hMsqrt, hsig2] <;> ring
  · field_simp [hMsqrt] <;> ring
  · field_simp [hBne, hMsqrt] <;> ring

end V0206Cert
