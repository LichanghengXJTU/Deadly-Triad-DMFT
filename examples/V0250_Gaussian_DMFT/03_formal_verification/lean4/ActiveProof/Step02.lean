import DMFTFoundations

noncomputable section

namespace V0250Cert

open DMFTFoundations

theorem v0250_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma etaw etapi sig_pi rho Delta R_act fstar : ℝ)
    (hsig : 0 < sig_pi)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (b_pi b_mu : ℝ) (theta_pi theta_mu : Vec) (psi : ℕ → Vec) (s_tau : ℕ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    ((b_mu - b_pi) +
        (Real.sqrt (M : ℝ))⁻¹ * dot M (fun j => theta_mu j - theta_pi j) (psi s_tau) =
      (b_mu - b_pi) +
        dot M (fun j => theta_mu j - theta_pi j) (psi s_tau) / Real.sqrt (M : ℝ)) ∧
    (etapi * force_pi sig_pi rho Delta R_act =
      etapi * rho * Delta * R_act / (sig_pi ^ 2)) ∧
    ((B : ℝ) *
        (((etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) * (fstar * rho * Delta)) +
          ((etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) * force_pi sig_pi rho Delta R_act)) =
      etaw * (fstar * rho * Delta) / Real.sqrt (N : ℝ) +
        etapi * force_pi sig_pi rho Delta R_act / Real.sqrt (M : ℝ)) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · simp only [div_eq_mul_inv]
        ring
      · constructor
        · unfold force_pi
          simp only [div_eq_mul_inv]
          ring
        · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
          have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
          have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr hNpos)
          have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr hMpos)
          have hBNne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
            mul_ne_zero hBne hsqrtNne
          have hBMne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
            mul_ne_zero hBne hsqrtMne
          field_simp [hBNne, hBMne, hBne, hsqrtNne, hsqrtMne] <;> ring

end V0250Cert
