import DMFTFoundations

noncomputable section

namespace V0198Cert

open DMFTFoundations

theorem v0198_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_f k_c k_a k_ap rho Delta R_act i_n mu_rate : ℝ)
    (phi psi psi' : ℕ → Vec)
    (w w_R theta_pi theta_mu eta : Vec)
    (s s_next : ℕ)
    (G : ℕ → ℕ → ℝ)
    (hN : (0 : ℝ) < (N : ℝ))
    (hM : (0 : ℝ) < (M : ℝ))
    (hB : (0 : ℝ) < (B : ℝ))
    (hsig : sig_pi ≠ 0) :
    (dirac_eval s (fun s1 => dirac_eval (s1 + 1) (fun s2 => G s1 s2)) =
      G s (s + 1))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    (((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (k_c * rho * Delta) *
          dot N w (phi s) +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (k_a * force_pi sig_pi rho Delta R_act) * dot M theta_pi (psi s) +
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (i_n + gamma * rho * k_a - k_ap) * dot M eta (psi' s_next)) =
      (1 / (B : ℝ)) *
        ((eta_w / Real.sqrt (N : ℝ)) * (k_c * rho * Delta) * dot N w (phi s) +
         (eta_pi / Real.sqrt (M : ℝ)) *
          (k_a * force_pi sig_pi rho Delta R_act) * dot M theta_pi (psi s) +
         (eta_f / Real.sqrt (M : ℝ)) *
          (i_n + gamma * rho * k_a - k_ap) * dot M eta (psi' s_next)))
    ∧
    (k_a * force_pi sig_pi rho Delta R_act =
      k_a * rho * Delta * R_act / (sig_pi ^ 2))
    ∧
    (∀ j : ℕ,
      theta_mu j + mu_rate * (theta_pi j - theta_mu j) =
        (1 - mu_rate) * theta_mu j + mu_rate * theta_pi j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination s (fun s1 => s1 + 1) G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hBne : (B : ℝ) ≠ 0 := ne_of_gt hB
    have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
    have hsqrtM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM)
    have hBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hBne hsqrtN
    have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsqrtM
    have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    field_simp [hBne, hBN, hBM, hsqrtN, hsqrtM, hsig2] <;> ring
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · intro j
    ring

end V0198Cert

end
