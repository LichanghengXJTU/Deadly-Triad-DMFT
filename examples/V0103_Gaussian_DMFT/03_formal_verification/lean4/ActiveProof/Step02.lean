import DMFTFoundations

noncomputable section

namespace V0103Cert

open DMFTFoundations

theorem v0103_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (sig_pi gamma rho Delta R_act eta_w eta_pi eta_f i_ind k_c : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi psi : ℕ → Vec) (w_R : Vec) (P : Param4)
    (s s_next j : ℕ)
    (Y1 Y2 Y3 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next - proj_V N phi P.p4_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun q => w_R q - P.p4_w q) (phi s) +
            gamma * dot N P.p4_w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (k_c * rho * Delta * phi s j) =
        eta_w * k_c * rho * Delta * phi s j /
          ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          force_pi sig_pi rho Delta R_act =
        eta_pi * rho * Delta * R_act /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (∀ s0 s1 : ℕ,
        i_ind + gamma * rho * (1 + proj_V M psi P.p4_aux s0) -
            (1 + proj_V M psi P.p4_aux s1) =
          i_ind + (gamma * rho - 1) +
            gamma * rho * proj_V M psi P.p4_aux s0 -
            proj_V M psi P.p4_aux s1) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (i_ind + gamma * rho * (1 + proj_V M psi P.p4_aux s) -
            (1 + proj_V M psi P.p4_aux s_next)) *
          psi s_next j =
        eta_f *
          (i_ind + gamma * rho * (1 + proj_V M psi P.p4_aux s) -
            (1 + proj_V M psi P.p4_aux s_next)) *
          psi s_next j / ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  have hB_pos_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_pos_real
  have hN_sqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos_real)
  have hM_sqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos_real)
  have hBN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB_ne hN_sqrt_ne
  have hBM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB_ne hM_sqrt_ne
  have hsig2_ne : sig_pi ^ 2 ≠ 0 := by
    simpa [pow_two] using mul_ne_zero hsig hsig
  have hBM_sig_ne :
      ((B : ℝ) * Real.sqrt (M : ℝ)) * sig_pi ^ 2 ≠ 0 :=
    mul_ne_zero hBM_ne hsig2_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [dirac_eval] using
      eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
  · field_simp [hBN_ne] <;> ring
  · unfold force_pi
    field_simp [hBM_ne, hsig2_ne, hBM_sig_ne] <;> ring
  · intro s0 s1
    ring
  · field_simp [hBM_ne, hM_sqrt_ne] <;> ring

end V0103Cert
