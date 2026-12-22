import DMFTFoundations

noncomputable section

namespace V0110Cert

open DMFTFoundations

theorem v0110_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi sig_pi : ℝ) (hsig : 0 < sig_pi)
    (rho Delta R_act phi_val psi_val fstar : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sB : ℝ) (hsB : 0 < sB) (hBsq : (B : ℝ) = sB ^ 2) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      eta_w / (sB * Real.sqrt (N : ℝ))) ∧
    (sB * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) =
      eta_pi / (sB * Real.sqrt (M : ℝ))) ∧
    (
      (sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) * (rho * Delta * phi_val) +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (fstar * force_pi sig_pi rho Delta R_act * psi_val)
      =
      (eta_w / (sB * Real.sqrt (N : ℝ))) * (rho * Delta * phi_val) +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (fstar * rho * Delta * R_act * psi_val / sig_pi ^ 2)
    ) := by
  have hDirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) :=
    eq06_dirac_embedding_elimination t1 t2 G
  have hTD :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hsBne : sB ≠ 0 := ne_of_gt hsB
  have hsBsqne : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsBne
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrtNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNposR
  have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsqrtNpos
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hMposR
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsqrtMpos
  have hdenN1 : sB ^ 2 * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsBsqne hsqrtNne
  have hdenN2 : sB * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsBne hsqrtNne
  have hdenM1 : sB ^ 2 * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hsBsqne hsqrtMne
  have hdenM2 : sB * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hsBne hsqrtMne
  have hcw :
      sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
        eta_w / (sB * Real.sqrt (N : ℝ)) := by
    rw [hBsq]
    field_simp [hsBne, hsBsqne, hsqrtNne, hdenN1, hdenN2]
    ring_nf
  have hcpi :
      sB * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) =
        eta_pi / (sB * Real.sqrt (M : ℝ)) := by
    rw [hBsq]
    field_simp [hsBne, hsBsqne, hsqrtMne, hdenM1, hdenM2]
    ring_nf
  have hforce_scalar :
      fstar * force_pi sig_pi rho Delta R_act * psi_val =
        fstar * rho * Delta * R_act * psi_val / sig_pi ^ 2 := by
    dsimp [force_pi]
    rw [div_eq_mul_inv]
    ring_nf
  have hterm2 :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (fstar * force_pi sig_pi rho Delta R_act * psi_val)
        =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (fstar * rho * Delta * R_act * psi_val / sig_pi ^ 2) := by
    rw [hforce_scalar]
  have hforce :
      (sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) * (rho * Delta * phi_val) +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (fstar * force_pi sig_pi rho Delta R_act * psi_val)
      =
      (eta_w / (sB * Real.sqrt (N : ℝ))) * (rho * Delta * phi_val) +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (fstar * rho * Delta * R_act * psi_val / sig_pi ^ 2) := by
    rw [hcw, hterm2]
  exact ⟨hDirac, hTD, hcw, hcpi, hforce⟩
end V0110Cert
