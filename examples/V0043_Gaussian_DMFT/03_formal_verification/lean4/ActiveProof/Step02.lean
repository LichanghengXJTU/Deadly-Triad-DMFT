import DMFTFoundations

noncomputable section

namespace V0043Cert

open DMFTFoundations

theorem v0043_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (sig_pi rho Delta R_act etaw etapi gamma k0 : ℝ) (hsig_pi : sig_pi ≠ 0)
    (phi : ℕ → Vec) (P : Param3) (w_R : Vec) (s s_next : ℕ)
    (Y1 Y2 Y3 : Type) (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p_w j) (phi s) +
          gamma * dot N P.p_w (phi s_next))) ∧
    ((sig_pi ^ 2) * force_pi sig_pi rho Delta R_act = rho * Delta * R_act) ∧
    ((B : ℝ) * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (rho * Delta * dot N P.p_w (phi s)) =
      (Real.sqrt (B : ℝ) * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
        Real.sqrt (B : ℝ) * (rho * Delta * dot N P.p_w (phi s))) ∧
    ((B : ℝ) * (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (k0 * force_pi sig_pi rho Delta R_act * dot N P.p_w (phi s)) =
      (etapi * k0 * force_pi sig_pi rho Delta R_act * dot N P.p_w (phi s)) /
        Real.sqrt (M : ℝ)) := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMs : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig_pi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    simpa [dirac_eval] using h1
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · field_simp [force_pi, hsig2] <;> ring
  · have hBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg B)
    calc
      (B : ℝ) * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (rho * Delta * dot N P.p_w (phi s))
        = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
            (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
            (rho * Delta * dot N P.p_w (phi s)) := by
          rw [hBsq]
      _ = (Real.sqrt (B : ℝ) * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
            Real.sqrt (B : ℝ) * (rho * Delta * dot N P.p_w (phi s)) := by
          ring
  · field_simp [force_pi, hBne, hMs, hsig2] <;> ring

end V0043Cert
