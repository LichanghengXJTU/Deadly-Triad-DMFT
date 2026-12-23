import DMFTFoundations

noncomputable section

namespace V0210Cert

open DMFTFoundations

theorem v0210_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*}
    (N M B : ℕ)
    (gamma eta_w eta_pi eta_f sig_pi : ℝ)
    (rho Delta fstar phi_s psi_s f_eta_in a_act m_pi F_eta psi_next : ℝ)
    (phi : ℕ → Vec)
    (X : Param4)
    (w_R : Vec)
    (s s_next : ℕ)
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hN : 0 < N)
    (hM : 0 < M)
    (hsig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi X.p4_w s_next - proj_V N phi X.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - X.p4_w j) (phi s) +
          gamma * dot N X.p4_w (phi s_next))) ∧
    ((B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (rho * Delta * fstar * phi_s) =
      eta_w * rho * Delta * fstar * phi_s / Real.sqrt (N : ℝ)) ∧
    (force_pi sig_pi rho Delta (a_act - m_pi) =
      rho * Delta * (a_act - m_pi) / (sig_pi ^ 2)) ∧
    ((B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (f_eta_in * force_pi sig_pi rho Delta (a_act - m_pi) * psi_s) =
      eta_pi * f_eta_in *
        (rho * Delta * (a_act - m_pi) / (sig_pi ^ 2)) * psi_s /
        Real.sqrt (M : ℝ)) ∧
    ((B : ℝ) * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * (F_eta * psi_next) =
      eta_f * F_eta * psi_next / Real.sqrt (M : ℝ)) ∧
    ((a_act - m_pi) / (sig_pi ^ 2) =
      a_act / (sig_pi ^ 2) - m_pi / (sig_pi ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi X.p4_w w_R s s_next
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
    have hBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hsN
    field_simp [hBN, hsN] <;> ring
  · rfl
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
    have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hsM
    have hsig2 : sig_pi ^ 2 ≠ 0 := by
      rw [pow_two]
      exact mul_ne_zero hsig hsig
    unfold force_pi
    field_simp [hBM, hsM, hsig2] <;> ring
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
    have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hsM
    field_simp [hBM, hsM] <;> ring
  · have hsig2 : sig_pi ^ 2 ≠ 0 := by
      rw [pow_two]
      exact mul_ne_zero hsig hsig
    field_simp [hsig2] <;> ring

end V0210Cert
