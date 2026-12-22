import DMFTFoundations

noncomputable section

namespace V0009Cert

open DMFTFoundations

theorem v0009_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act f_star phi_s psi_s F_pi : ℝ) :
    dirac_eval s (fun x : ℕ =>
        dirac_eval (s_next + x) (fun y : ℕ => (x : ℝ) + (y : ℝ))) =
      (s : ℝ) + ((s_next + s : ℕ) : ℝ)
    ∧ proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))
    ∧ force_pi sig_pi rho Delta R_act * psi_s =
      (rho * psi_s / sig_pi ^ 2) * (Delta * R_act)
    ∧ (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) *
        (f_star * rho * Delta * phi_s) =
      eta_w * (f_star * rho * Delta * phi_s) / Real.sqrt (N : ℝ)
    ∧ (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) * F_pi =
      eta_pi * F_pi / Real.sqrt (M : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hsNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsNpos
  have hsMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsMpos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination s
      (fun x : ℕ => s_next + x) (fun x y => (x : ℝ) + (y : ℝ))
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [force_pi, div_eq_mul_inv]
    ring
  · have hprodN : ((B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
      mul_ne_zero hBne hsNne
    field_simp [hprodN, hBne, hsNne]
    ring
  · have hprodM : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 :=
      mul_ne_zero hBne hsMne
    field_simp [hprodM, hBne, hsMne]
    ring
end V0009Cert
