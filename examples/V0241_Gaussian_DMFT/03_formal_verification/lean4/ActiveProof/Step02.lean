import DMFTFoundations

noncomputable section

namespace V0241Cert

open DMFTFoundations

theorem v0241_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (sig_pi eta_w eta_pi gamma rho delta_val Ract k0 phiv psiv : ℝ)
    (h_sig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ) :
    (∀ (Y1 Y2 Y3 : Type) (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3) (G : Y1 → Y2 → Y3 → ℝ),
        dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) ∧
    (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * delta_val * phiv) =
      eta_w * rho * delta_val * phiv / ((B : ℝ) * Real.sqrt (N : ℝ)) ∧
    (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (k0 * force_pi sig_pi rho delta_val Ract * psiv) =
      eta_pi * k0 * rho * delta_val * Ract * psiv /
        ((B : ℝ) * Real.sqrt (M : ℝ) * (sig_pi ^ 2)) := by
  constructor
  · intro Y1 Y2 Y3 t1 t2 t3 G
    simp [dirac_eval]
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · have hB_ne : (B : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hB)
    have hN_pos : 0 < (N : ℝ) := by
      exact_mod_cast hN
    have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hN_pos)
    have hdenN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hB_ne hsqrtN_ne
    field_simp [hdenN]
    ring
  · unfold force_pi
    have hB_ne : (B : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hB)
    have hM_pos : 0 < (M : ℝ) := by
      exact_mod_cast hM
    have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hM_pos)
    have hdenM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hB_ne hsqrtM_ne
    have h_sig2 : sig_pi ^ 2 ≠ 0 := by
      rw [pow_two]
      exact mul_ne_zero h_sig h_sig
    field_simp [hdenM, h_sig2]
    ring

end V0241Cert

end
