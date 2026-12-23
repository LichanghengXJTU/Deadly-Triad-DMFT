import DMFTFoundations

noncomputable section

namespace V0236Cert

open DMFTFoundations

theorem v0236_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (sB : ℝ) (hsB : sB ≠ 0) (hB_sq : (B : ℝ) = sB ^ 2)
    (sig_pi rho DeltaVal R_act gamma eta_w c_eta i0 : ℝ)
    (phi psi : ℕ → Vec) (w w_R eta_vec : Vec) (s s_next : ℕ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (G : ℝ → ℝ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho DeltaVal R_act =
      rho * DeltaVal * (1 / (sig_pi ^ 2)) * R_act) ∧
    (eta_w / (Real.sqrt (N : ℝ) * sB) =
      sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ∧
    (c_eta * (i0 + gamma * rho * (1 + proj_V M psi eta_vec s) -
        (1 + proj_V M psi eta_vec s_next)) =
      c_eta * ((i0 - 1 + gamma * rho) +
        gamma * rho * proj_V M psi eta_vec s - proj_V M psi eta_vec s_next)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    ring
  · have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNposR
    have hsNne : Real.sqrt (N : ℝ) ≠ 0 := hsNpos.ne'
    have hsB2ne : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
    have hden1 : Real.sqrt (N : ℝ) * sB ≠ 0 := mul_ne_zero hsNne hsB
    have hden2 : sB ^ 2 * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB2ne hsNne
    rw [hB_sq]
    field_simp [hden1, hden2]
    ring
  · ring

end V0236Cert
