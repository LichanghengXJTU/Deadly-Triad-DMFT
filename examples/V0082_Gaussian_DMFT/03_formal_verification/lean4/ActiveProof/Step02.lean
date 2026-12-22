import DMFTFoundations

noncomputable section

namespace V0082Cert

open DMFTFoundations

theorem v0082_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (Y1 Y2 Y3 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (gamma eps sig_pi rho Delta R_act : ℝ)
    (k_c k_a i_base eta_w eta_pi eta_f : ℝ)
    (theta : Param4) (w_R : Vec) (phi psi : ℕ → Vec) (s s' : ℕ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (hsig : sig_pi ≠ 0)
    (hrho : 0 < rho) (heps : eps < 1)
    (hrho_bound : rho * (1 - eps) ≤ 1) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))))
        = G t1 (t2 t1) (t3 t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi theta.p4_w s' -
        proj_V N phi theta.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - theta.p4_w j) (phi s) +
          gamma * dot N theta.p4_w (phi s'))) ∧
    (0 < rho ∧ rho ≤ 1 / (1 - eps)) ∧
    ((fun j => ((B : ℝ) * Real.sqrt (N : ℝ)) *
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (k_c * rho * Delta * phi s j)) =
      (fun j => eta_w * k_c * rho * Delta * phi s j)) ∧
    ((fun j => ((B : ℝ) * Real.sqrt (M : ℝ)) * (sig_pi ^ 2) *
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (k_a * force_pi sig_pi rho Delta R_act * psi s j)) =
      (fun j => eta_pi * k_a * rho * Delta * R_act * psi s j)) ∧
    ((fun j => ((B : ℝ) * Real.sqrt (M : ℝ)) *
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_base + gamma * rho *
          (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M theta.p4_aux (psi s)) -
          (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M theta.p4_aux (psi s'))) *
        psi s' j) =
      (fun j => eta_f *
        (i_base + gamma * rho *
          (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M theta.p4_aux (psi s)) -
          (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M theta.p4_aux (psi s'))) *
        psi s' j)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMr
  have hBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hBr) (ne_of_gt hsN)
  have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hBr) (ne_of_gt hsM)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 => G t1 (t2 t1) y3) := by
        exact eq06_dirac_embedding_elimination t1 t2
          (fun y1 y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
        rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi theta.p4_w w_R s s'
  · constructor
    · exact hrho
    · have hpos : 0 < 1 - eps := by linarith
      rw [le_div_iff₀ hpos]
      exact hrho_bound
  · funext j
    field_simp [hBN]
    ring
  · funext j
    dsimp [force_pi]
    field_simp [hBM, hsig2]
    ring
  · funext j
    have hcancel : (B : ℝ) * Real.sqrt (M : ℝ) *
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) = eta_f := by
      field_simp [hBM]
    rw [hcancel]

end V0082Cert
