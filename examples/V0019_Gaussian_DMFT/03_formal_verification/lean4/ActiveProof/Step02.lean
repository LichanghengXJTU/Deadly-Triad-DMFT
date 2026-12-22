import DMFTFoundations

noncomputable section

namespace V0019Cert

open DMFTFoundations

theorem v0019_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type}
    (N M B : ℕ)
    (sig_pi gamma eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (rho Delta R_act f_star phi_s psi_s : ℝ)
    (hB : 0 < B) (hN : 0 < N) (hM : 0 < M) (hspi : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
          proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
    ∧ (Real.sqrt (B : ℝ) *
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
        eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)))
    ∧ ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          ((B : ℝ) * (rho * Delta * phi_s)) =
        eta_w * (rho * Delta * phi_s) / Real.sqrt (N : ℝ))
    ∧ (Real.sqrt (B : ℝ) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) =
        eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)))
    ∧ ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((B : ℝ) * (f_star * force_pi sig_pi rho Delta R_act * psi_s)) =
        eta_pi * (f_star *
          (rho * Delta * R_act / sig_pi ^ 2) * psi_s) /
          Real.sqrt (M : ℝ)) := by
  have hBreal_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMreal_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBreal_ne : (B : ℝ) ≠ 0 := ne_of_gt hBreal_pos
  have hBroot_ne : Real.sqrt (B : ℝ) ≠ 0 := by
    intro hzero
    have hsq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) :=
      Real.sq_sqrt (le_of_lt hBreal_pos)
    rw [hzero] at hsq
    norm_num at hsq
    linarith
  have hNroot_ne : Real.sqrt (N : ℝ) ≠ 0 := by
    intro hzero
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) :=
      Real.sq_sqrt (le_of_lt hNreal_pos)
    rw [hzero] at hsq
    norm_num at hsq
    linarith
  have hMroot_ne : Real.sqrt (M : ℝ) ≠ 0 := by
    intro hzero
    have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) :=
      Real.sq_sqrt (le_of_lt hMreal_pos)
    rw [hzero] at hsq
    norm_num at hsq
    linarith
  have hBsq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) :=
    Real.sq_sqrt (le_of_lt hBreal_pos)
  have hBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hBreal_pos)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t2 t1) (fun y2 =>
              dirac_eval (t3 t1 y2) (fun y3 => G t1 y2 y3)) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 =>
                dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
            exact eq06_dirac_embedding_elimination (t2 t1)
              (fun y2 => t3 t1 y2) (fun y2 y3 => G t1 y2 y3)
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hBN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hBreal_ne hNroot_ne
    have hBsqrtN_ne : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hBroot_ne hNroot_ne
    field_simp [hBreal_ne, hNroot_ne, hBroot_ne, hBN_ne, hBsqrtN_ne]
    calc
      Real.sqrt (B : ℝ) * eta_w * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
          = eta_w * ((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (N : ℝ)) := by ring
      _ = eta_w * ((B : ℝ) * Real.sqrt (N : ℝ)) := by rw [hBmul]
  · have hBN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hBreal_ne hNroot_ne
    field_simp [hBreal_ne, hNroot_ne, hBN_ne]
    ring
  · have hBM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBreal_ne hMroot_ne
    have hBsqrtM_ne : Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBroot_ne hMroot_ne
    field_simp [hBreal_ne, hMroot_ne, hBroot_ne, hBM_ne, hBsqrtM_ne]
    calc
      Real.sqrt (B : ℝ) * eta_pi * (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))
          = eta_pi * ((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (M : ℝ)) := by ring
      _ = eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ)) := by rw [hBmul]
  · unfold force_pi
    have hBM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBreal_ne hMroot_ne
    have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
    field_simp [hBreal_ne, hMroot_ne, hBM_ne, hspi2]
    ring

end V0019Cert
