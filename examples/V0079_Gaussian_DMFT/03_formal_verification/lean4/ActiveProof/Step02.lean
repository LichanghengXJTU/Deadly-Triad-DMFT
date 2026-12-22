import DMFTFoundations

noncomputable section

namespace V0079Cert

open DMFTFoundations

theorem v0079_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma Delta sig_pi rho R_act eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (iimp kc fetaS psiP : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B) (hsig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) ∧
    (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) =
      Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((rho * Delta * R_act) / (sig_pi ^ 2)) =
      eta_pi * (rho * Delta * R_act) /
        ((B : ℝ) * Real.sqrt (M : ℝ) * (sig_pi ^ 2))) ∧
    (rho * Delta * (R_act * psiP) / (sig_pi ^ 2) =
      rho * Delta * (R_act / (sig_pi ^ 2)) * psiP) ∧
    (((iimp + gamma * rho * kc - fetaS) * psiP) =
      iimp * psiP + gamma * rho * kc * psiP - fetaS * psiP) := by
  have hB_real_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hB_real_ne : (B : ℝ) ≠ 0 := hB_real_pos.ne'
  have hN_sqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_real_pos).ne'
  have hB_sqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB_real_pos).ne'
  have hM_sqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_real_pos).ne'
  have hBsqrtN_ne : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hB_sqrt_ne hN_sqrt_ne
  have hBrealNsqrt_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hB_real_ne hN_sqrt_ne
  have hBrealMsqrt_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hB_real_ne hM_sqrt_ne
  have hsig2_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · field_simp [hB_real_ne, hB_sqrt_ne, hN_sqrt_ne, hBsqrtN_ne, hBrealNsqrt_ne]
    ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg B)] <;> ring
  constructor
  · field_simp [hBrealMsqrt_ne, hsig2_ne] <;> ring
  constructor
  · field_simp [hsig2_ne] <;> ring
  · ring

end V0079Cert

end
