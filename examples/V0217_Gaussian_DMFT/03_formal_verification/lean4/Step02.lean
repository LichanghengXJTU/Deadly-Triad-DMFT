import DMFTFoundations

noncomputable section

namespace V0217Cert

open DMFTFoundations

theorem v0217_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi sig_pi rho Delta fstar R_act phis psis : ℝ)
    (hsig : sig_pi ≠ 0)
    (w w_R : Vec) (phi : ℕ → Vec) (s s_next : ℕ) :
    (dirac_eval s (fun y1 : ℕ =>
      dirac_eval (y1 + 1) (fun y2 : ℕ =>
        dirac_eval (force_pi sig_pi rho Delta R_act + (y2 : ℝ)) (fun y3 : ℝ =>
          proj_V N phi w_R y1 + gamma * proj_V N phi w s_next + y3 + (y2 : ℝ))))
      = proj_V N phi w_R s + gamma * proj_V N phi w s_next
          + (force_pi sig_pi rho Delta R_act + ((s + 1 : ℕ) : ℝ)) + ((s + 1 : ℕ) : ℝ))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)))
    ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta * phis) =
      eta_w * rho * Delta * phis / ((B : ℝ) * Real.sqrt (N : ℝ)))
    ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (fstar * force_pi sig_pi rho Delta R_act * psis) =
      eta_pi * fstar * rho * Delta * R_act * psis /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set sB : ℝ := Real.sqrt (B : ℝ) with hsBdef
  have hsBpos : 0 < sB := by
    rw [hsBdef]
    exact Real.sqrt_pos.mpr hBpos
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hsB : sB ≠ 0 := ne_of_gt hsBpos
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hBsq : sB ^ 2 = (B : ℝ) := by
    rw [hsBdef]
    exact Real.sq_sqrt (le_of_lt hBpos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination
      (t1 := s)
      (t2 := fun y1 : ℕ => y1 + 1)
      (G := fun (y1 y2 : ℕ) =>
        dirac_eval (force_pi sig_pi rho Delta R_act + (y2 : ℝ)) (fun y3 : ℝ =>
          proj_V N phi w_R y1 + gamma * proj_V N phi w s_next + y3 + (y2 : ℝ)))
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [← hBsq]
    have hden1 : sB ^ 2 * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hsB) hsN
    have hden2 : sB * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB hsN
    field_simp [hden1, hden2]
    ring
  · have hden : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hBne hsN
    field_simp [hden]
    ring
  · unfold force_pi
    have hdenBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsM
    have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    have hden : (B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2 ≠ 0 :=
      mul_ne_zero hdenBM hsig2
    field_simp [hdenBM, hsig2, hden]
    ring

end V0217Cert
