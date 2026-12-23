import DMFTFoundations

noncomputable section

namespace V0214Cert

open DMFTFoundations

theorem v0214_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (sig_pi sig_mu tau xi rho Delta R_act : ℝ)
    (eta_w eta_pi eta_f eta_mu gamma lambda : ℝ)
    (hsig : sig_pi ≠ 0)
    (f_eta_s f_eta_sp in_state : ℝ)
    (G : ℕ → ℕ → ℝ) (next_s : ℕ → ℕ)
    (phi psi : ℕ → Vec) (w w_R theta_pi theta_mu eta_v : Vec)
    (s s_next : ℕ) :
    dirac_eval s (fun y1 => dirac_eval (next_s y1) (fun y2 => G y1 y2)) = G s (next_s s) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (((B : ℝ) * Real.sqrt (N : ℝ)) *
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) = eta_w) ∧
    (((B : ℝ) * Real.sqrt (M : ℝ)) *
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) = eta_pi) ∧
    (((B : ℝ) * Real.sqrt (M : ℝ)) *
      (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) = eta_f) ∧
    (sig_pi ^ 2 * (f_eta_s * force_pi sig_pi rho Delta R_act) =
      R_act * (f_eta_s * rho * Delta)) ∧
    ((((B : ℝ) * Real.sqrt (M : ℝ)) *
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
        * force_pi sig_pi rho Delta R_act * dot M theta_pi (psi s)
      - eta_pi * (rho * Delta * R_act / (sig_pi ^ 2)) * dot M theta_pi (psi s)) = 0) ∧
    ((((B : ℝ) * Real.sqrt (M : ℝ)) *
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)))
        * (in_state + gamma * rho * f_eta_s - f_eta_sp) * dot M eta_v (psi s_next)
      - eta_f * (in_state + gamma * rho * f_eta_s - f_eta_sp)
          * dot M eta_v (psi s_next)) = 0) ∧
    ((Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
      (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
        - Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) = 0) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsqrtBpos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hBpos
  have hsqrtNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hBNne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (mul_pos hBpos hsqrtNpos)
  have hBMne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (mul_pos hBpos hsqrtMpos)
  have hdirac :
      dirac_eval s (fun y1 => dirac_eval (next_s y1) (fun y2 => G y1 y2)) =
        G s (next_s s) :=
    eq06_dirac_embedding_elimination s next_s G
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hcw :
      ((B : ℝ) * Real.sqrt (N : ℝ)) *
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) = eta_w := by
    field_simp [hBNne] <;> ring
  have hcpi :
      ((B : ℝ) * Real.sqrt (M : ℝ)) *
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) = eta_pi := by
    field_simp [hBMne] <;> ring
  have hceta :
      ((B : ℝ) * Real.sqrt (M : ℝ)) *
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) = eta_f := by
    field_simp [hBMne] <;> ring
  have hforce :
      sig_pi ^ 2 * (f_eta_s * force_pi sig_pi rho Delta R_act) =
        R_act * (f_eta_s * rho * Delta) := by
    unfold force_pi
    field_simp [hsig, pow_ne_zero 2 hsig] <;> ring
  have hactor :
      (((B : ℝ) * Real.sqrt (M : ℝ)) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
          * force_pi sig_pi rho Delta R_act * dot M theta_pi (psi s)
        - eta_pi * (rho * Delta * R_act / (sig_pi ^ 2)) * dot M theta_pi (psi s)) = 0 := by
    rw [hcpi]
    unfold force_pi
    ring
  have heta :
      (((B : ℝ) * Real.sqrt (M : ℝ)) *
          (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)))
          * (in_state + gamma * rho * f_eta_s - f_eta_sp) * dot M eta_v (psi s_next)
        - eta_f * (in_state + gamma * rho * f_eta_s - f_eta_sp)
            * dot M eta_v (psi s_next)) = 0 := by
    rw [hceta]
    ring
  have hD1ne : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (mul_pos hsqrtBpos hsqrtNpos)
  have hsqrtBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hBpos)
  have hterm1 :
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
        (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) = eta_w := by
    field_simp [hD1ne] <;> ring
  have hterm2 :
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
        (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) = eta_w := by
    calc
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
          (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))))
          = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
              (Real.sqrt (N : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) := by ring
      _ = (B : ℝ) *
            (Real.sqrt (N : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) := by
            rw [hsqrtBsq]
      _ = eta_w := by
            field_simp [hBNne] <;> ring
  have hwres :
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
        (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
          - Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) = 0 := by
    calc
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
          (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
            - Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))))
          = (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
              (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)))
            - (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
              (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) := by ring
      _ = eta_w - eta_w := by rw [hterm1, hterm2]
      _ = 0 := by ring
  exact ⟨hdirac, htd, hcw, hcpi, hceta, hforce, hactor, heta, hwres⟩

end V0214Cert
