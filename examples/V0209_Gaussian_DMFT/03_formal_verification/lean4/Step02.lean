import DMFTFoundations

noncomputable section

namespace V0209Cert

open DMFTFoundations

theorem v0209_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (etaw etapi sig_pi sig_mu gamma rho Delta R_act fstar : ℝ)
    (hB : 0 < (B : ℝ))
    (hN : 0 < (N : ℝ))
    (hM : 0 < (M : ℝ))
    (phi psi : ℕ → Vec)
    (w w_R : Vec) (s s_next j : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun k => w_R k - w k) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (((B : ℝ) * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (fstar * rho * Delta) * phi s j) =
      (etaw / Real.sqrt (N : ℝ)) * (fstar * rho * Delta) * phi s j) ∧
    (((B : ℝ) * (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        fstar * force_pi sig_pi rho Delta R_act * psi s j) =
      (etapi / Real.sqrt (M : ℝ)) * fstar *
        force_pi sig_pi rho Delta R_act * psi s j) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2)) := by
  have hdirac :
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 t1 (t2 t1)) := by
    rw [eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))]
    rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun k => w_R k - w k) (phi s) +
            gamma * dot N w (phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hw :
      ((B : ℝ) * (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (fstar * rho * Delta) * phi s j) =
        (etaw / Real.sqrt (N : ℝ)) * (fstar * rho * Delta) * phi s j := by
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hB
    have hsN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
    field_simp [hBne, hsN] <;> ring
  have hactor :
      ((B : ℝ) * (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          fstar * force_pi sig_pi rho Delta R_act * psi s j) =
        (etapi / Real.sqrt (M : ℝ)) * fstar *
          force_pi sig_pi rho Delta R_act * psi s j := by
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hB
    have hsM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM)
    field_simp [hBne, hsM] <;> ring
  have hforce :
      force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act * (1 / sig_pi ^ 2) := by
    rw [force_pi, div_eq_mul_inv, one_div]
  exact ⟨hdirac, ⟨htd, ⟨hw, ⟨hactor, hforce⟩⟩⟩⟩

end V0209Cert
