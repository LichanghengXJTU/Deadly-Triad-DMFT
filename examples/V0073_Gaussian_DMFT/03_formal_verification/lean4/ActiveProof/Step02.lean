import DMFTFoundations

noncomputable section

namespace V0073Cert

open DMFTFoundations

theorem v0073_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (sig_pi gamma eta_w eta_pi kc fstar rho Delta R_act phi psi : ℝ)
    (hsig : sig_pi ≠ 0)
    (w w_R : Vec) (phi_vec : ℕ → Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi_vec w_R s + gamma * proj_V N phi_vec w s_next -
        proj_V N phi_vec w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi_vec s) +
          gamma * dot N w (phi_vec s_next))) ∧
    (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)) *
        (fstar * force_pi sig_pi rho Delta R_act * psi) =
      eta_pi * fstar * rho * Delta * R_act * psi /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) *
        (kc * rho * Delta * phi) =
      eta_w * kc * rho * Delta * phi /
        ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) =
      Real.sqrt (B : ℝ) *
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBneR : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNposR)
  have hsqrtM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMposR)
  have hsqrtB : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hBposR)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt hB0
  have hBmM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hBneR hsqrtM
  have hBmM2 : ((B : ℝ) * Real.sqrt (M : ℝ)) * sig_pi ^ 2 ≠ 0 :=
    mul_ne_zero hBmM hsig2
  have hBmN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hBneR hsqrtN
  have hBsqrtN : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hsqrtB hsqrtN
  have hBsqrtBN : Real.sqrt (B : ℝ) *
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
    mul_ne_zero hsqrtB hBsqrtN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t2 t1) (fun y2 =>
              dirac_eval (t3 t1 y2) (fun y3 => G t1 y2 y3)) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
            exact eq06_dirac_embedding_elimination (t2 t1)
              (fun y2 => t3 t1 y2) (fun y2 y3 => G t1 y2 y3)
  · exact eq03_v0001_td_residual_decomp N gamma phi_vec w w_R s s_next
  · unfold force_pi
    field_simp [hBmM, hBmM2, hsig2] <;> ring
  · field_simp [hBmN] <;> ring
  · have hden : (B : ℝ) * Real.sqrt (N : ℝ) =
        Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
      calc
        (B : ℝ) * Real.sqrt (N : ℝ)
            = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (N : ℝ) := by
                rw [hBsq]
        _ = Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
                rw [mul_assoc]
    rw [hden]
    field_simp [hBsqrtN, hBsqrtBN, hsqrtB, hsqrtN] <;> ring

end V0073Cert
