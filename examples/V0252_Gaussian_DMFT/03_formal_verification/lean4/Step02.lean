import DMFTFoundations

noncomputable section

namespace V0252Cert

open DMFTFoundations

theorem v0252_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi sig_mu rho Delta R_act kc ka : ℝ)
    (hsigpi : sig_pi ≠ 0)
    (etaw etapi : ℝ)
    (phi psi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (p : Param3) (b_pi b_mu xi : ℝ)
    (t1 : Param3) (t2 : Param3 → Vec) (t3 : Param3 → Vec → Vec)
    (G : Param3 → Vec → Vec → ℝ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) * ((B : ℝ) * (kc * rho * Delta))
      = etaw * (kc * rho * Delta) / Real.sqrt (N : ℝ)) ∧
    ((etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((B : ℝ) * (ka * force_pi sig_pi rho Delta R_act))
      = etapi * ka * rho * Delta * R_act /
        (Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p_mu (psi s) + sig_mu * xi)
      - (b_pi + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p_pi (psi s))
      = ((b_mu - b_pi) + (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun j => p.p_mu j - p.p_pi j) (psi s)) + sig_mu * xi) := by
  have hBposR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNposR
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMposR
  have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsqrtN_pos
  have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsqrtM_pos
  have hsigpi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · field_simp [hB_ne, hsqrtN_ne]
        ring
      · constructor
        · unfold force_pi
          field_simp [hB_ne, hsqrtM_ne, hsigpi2]
          ring
        · rw [dot_sub_l M p.p_mu p.p_pi (psi s)]
          ring

end V0252Cert

end
