import DMFTFoundations

noncomputable section

namespace V0215Cert

open DMFTFoundations

theorem v0215_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi sig_pi rho Delta R_act phi_val psi_val : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (c_w c_pi : ℝ)
    (hc_w : c_w = eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (hc_pi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       (Real.sqrt (N : ℝ))⁻¹ *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ ((B : ℝ) * Real.sqrt (N : ℝ) * c_w * (rho * Delta * phi_val) =
       eta_w * rho * Delta * phi_val)
    ∧ ((B : ℝ) * Real.sqrt (M : ℝ) * c_pi *
          (force_pi sig_pi rho Delta R_act * psi_val) =
       eta_pi * (rho * Delta * R_act * psi_val / (sig_pi ^ 2)))
    ∧ (sig_pi ^ 2 * (force_pi sig_pi rho Delta R_act * psi_val) =
       rho * Delta * R_act * psi_val) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [hc_w]
    field_simp [hBne, hsqrtN_ne] <;> ring
  · rw [hc_pi]
    unfold force_pi
    field_simp [hBne, hsqrtM_ne, hsig2] <;> ring
  · unfold force_pi
    field_simp [hsig2] <;> ring

end V0215Cert
