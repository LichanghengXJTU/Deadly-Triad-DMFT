import DMFTFoundations

noncomputable section

namespace V0108Cert

open DMFTFoundations

theorem v0108_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (etaw etapi sigpi gamma rho Delta tau R_act : ℝ)
    (phi psi : ℕ → Vec)
    (w_R : Vec)
    (Phi : Param3)
    (s s_next : ℕ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (hsig : sigpi ≠ 0) :
    (dirac_eval Delta
      (fun yDelta =>
        dirac_eval tau
          (fun yTau =>
            dirac_eval (sigpi * yDelta + yTau)
              (fun yComb => rho * yComb + R_act)))) =
      rho * (sigpi * Delta + tau) + R_act ∧
    (proj_V N phi w_R s + gamma * proj_V N phi Phi.p_w s_next -
        proj_V N phi Phi.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - Phi.p_w j) (phi s) +
          gamma * dot N Phi.p_w (phi s_next))) ∧
    (dot N (fun j => w_R j - Phi.p_w j) (phi s) =
      dot N w_R (phi s) - dot N Phi.p_w (phi s)) ∧
    ((etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (rho * Delta * dot N Phi.p_w (phi s)) =
      (etaw * rho * Delta * dot N Phi.p_w (phi s)) /
        ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (force_pi sigpi rho Delta R_act * dot M Phi.p_pi (psi s)) =
      (etapi * rho * Delta * R_act * dot M Phi.p_pi (psi s)) /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sigpi ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hdirac := eq06_dirac_embedding_elimination Delta
        (fun _ : ℝ => tau)
        (fun yDelta yTau =>
          dirac_eval (sigpi * yDelta + yTau)
            (fun yComb => rho * yComb + R_act))
    simpa only [dirac_eval] using hdirac
  · exact eq03_v0001_td_residual_decomp N gamma phi Phi.p_w w_R s s_next
  · exact dot_sub_l N w_R Phi.p_w (phi s)
  · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hdenN : ((B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 := mul_ne_zero hBne hNsqrt_ne
    field_simp [hdenN] <;> ring
  · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hMsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
    have hdenM : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 := mul_ne_zero hBne hMsqrt_ne
    have hsig2 : sigpi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    unfold force_pi
    field_simp [hdenM, hsig2] <;> ring

end V0108Cert
