import DMFTFoundations

noncomputable section

namespace V0093Cert

open DMFTFoundations

theorem v0093_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (sig_pi eta_pi eta_w gamma : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B) (hsig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next b0 : ℕ)
    (rho Delta R_act psi_val f_star phi_val : ℝ) :
    (dirac_eval s
        (fun s1 => dirac_eval s_next
          (fun s2 => dirac_eval b0
            (fun b => rho + Delta * ((s1 : ℝ) + (s2 : ℝ) + (b : ℝ))))) =
      rho + Delta * ((s : ℝ) + (s_next : ℝ) + (b0 : ℝ)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ ((Real.sqrt (B : ℝ) *
          (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))))) *
        (f_star * rho * Delta * phi_val) =
        eta_w * (f_star * rho * Delta * phi_val) / Real.sqrt (N : ℝ))
    ∧ ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) *
        (force_pi sig_pi rho Delta R_act * psi_val) =
        eta_pi * rho * Delta * R_act * psi_val /
          (Real.sqrt (M : ℝ) * sig_pi ^ 2)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval s
          (fun s1 => dirac_eval s_next
            (fun s2 => dirac_eval b0
              (fun b => rho + Delta * ((s1 : ℝ) + (s2 : ℝ) + (b : ℝ)))))
        = dirac_eval b0
            (fun b => rho + Delta * ((s : ℝ) + (s_next : ℝ) + (b : ℝ))) := by
          exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ)
            s (fun _ : ℕ => s_next)
            (fun s1 s2 => dirac_eval b0
              (fun b => rho + Delta * ((s1 : ℝ) + (s2 : ℝ) + (b : ℝ))))
      _ = rho + Delta * ((s : ℝ) + (s_next : ℝ) + (b0 : ℝ)) := by
          rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt hB0
    calc
      (Real.sqrt (B : ℝ) *
          (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))))) *
        (f_star * rho * Delta * phi_val)
        = ((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
            (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
            (f_star * rho * Delta * phi_val) := by
              rw [← mul_assoc (Real.sqrt (B : ℝ)) (Real.sqrt (B : ℝ))
                (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))]
      _ = ((B : ℝ) *
            (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
            (f_star * rho * Delta * phi_val) := by
              rw [hBsq]
      _ = eta_w * (f_star * rho * Delta * phi_val) / Real.sqrt (N : ℝ) := by
              field_simp [ne_of_gt hBpos, hsN] <;> ring
  · unfold force_pi
    field_simp [ne_of_gt hBpos, hsM, hsig, pow_ne_zero 2 hsig] <;> ring

end V0093Cert
