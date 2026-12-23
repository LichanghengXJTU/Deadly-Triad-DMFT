import DMFTFoundations

noncomputable section

namespace V0150Cert

open DMFTFoundations

theorem v0150_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (Gf : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (Theta ThetaR : Param3)
    (phi : ℕ → Vec) (s s_next : ℕ)
    (gamma eta_w eta_pi rho Delta R_act psi_w psi_pi x_s sig_pi : ℝ)
    (hsig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => Gf y1 y2 y3))) =
      Gf t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi ThetaR.p_w s
        + gamma * proj_V N phi Theta.p_w s_next
        - proj_V N phi Theta.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => ThetaR.p_w j - Theta.p_w j) (phi s)
          + gamma * dot N Theta.p_w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        ((B : ℝ) * (rho * Delta * psi_w)) =
      (eta_w / Real.sqrt (N : ℝ)) * (rho * Delta * psi_w)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((1 + (1 / 2) * x_s) * psi_pi *
          force_pi sig_pi rho Delta R_act) =
      eta_pi * (1 + (1 / 2) * x_s) * rho * Delta * R_act * psi_pi /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) := by
  constructor
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => Gf y1 y2 y3)))
          = dirac_eval (t2 t1) (fun y2 =>
              dirac_eval (t3 t1 y2) (fun y3 => Gf t1 y2 y3)) := rfl
      _ = Gf t1 (t2 t1) (t3 t1 (t2 t1)) :=
          eq06_dirac_embedding_elimination (t2 t1) (t3 t1)
            (fun y2 y3 => Gf t1 y2 y3)
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi Theta.p_w ThetaR.p_w s s_next
  constructor
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    have hsqrtNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsqrtNpos
    have hBNne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hBne hsqrtNne
    field_simp [hBne, hBNne, hsqrtNne]
    ring
  · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
    have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsqrtMpos
    have hBMne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBne hsqrtMne
    have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    have hBM2 : (B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2 ≠ 0 :=
      mul_ne_zero hBMne hsig2
    unfold force_pi
    field_simp [hBne, hBMne, hsqrtMne, hsig, hsig2, hBM2]
    ring

end V0150Cert
