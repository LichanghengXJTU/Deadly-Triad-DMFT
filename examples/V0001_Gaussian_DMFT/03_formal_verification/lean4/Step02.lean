import DMFTFoundations

noncomputable section

namespace V0001Cert

open DMFTFoundations

private def step02_cw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

private def step02_cpi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

private def step02_kw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  Real.sqrt (B : ℝ) * step02_cw B N eta_w

private def step02_Fw (rho Delta phis : ℝ) : ℝ :=
  rho * Delta * phis

private def step02_Fpi (sig_pi rho Delta R_act psip : ℝ) : ℝ :=
  rho * Delta * R_act * psip / (sig_pi ^ 2)

theorem v0001_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ) (t1 : ℝ) (t2 : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (eta_w eta_pi sig_pi rho Delta R_act phis psip : ℝ)
    (hBpos : 0 < B) (hNpos : 0 < N) (hMpos : 0 < M)
    (hsig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => F y1 y2))
      = F t1 (t2 t1))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next
        - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s)
            + gamma * dot N w (phi s_next)))
    ∧
    (step02_kw B N eta_w * step02_Fw rho Delta phis / Real.sqrt (B : ℝ)
        + step02_cpi B M eta_pi * step02_Fpi sig_pi rho Delta R_act psip
      = eta_w * rho * Delta * phis / ((B : ℝ) * Real.sqrt (N : ℝ))
        + eta_pi * rho * Delta * R_act * psip /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2))
    ∧
    (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act) := by
  have hB_real_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_real_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_real_pos
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_real_pos
  have hsqrtB_ne : Real.sqrt (B : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hB_real_pos)
  have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hN_real_pos)
  have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hM_real_pos)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  have hBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB_ne hsqrtN_ne
  have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB_ne hsqrtM_ne
  have hBMsig : (B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2 ≠ 0 := mul_ne_zero hBM hsig2
  have hFw : step02_kw B N eta_w * step02_Fw rho Delta phis / Real.sqrt (B : ℝ)
      = eta_w * rho * Delta * phis / ((B : ℝ) * Real.sqrt (N : ℝ)) := by
    unfold step02_kw step02_cw step02_Fw
    field_simp [hB_ne, hN_ne, hsqrtB_ne, hsqrtN_ne, hBN] <;> ring_nf
  have hFpi : step02_cpi B M eta_pi * step02_Fpi sig_pi rho Delta R_act psip
      = eta_pi * rho * Delta * R_act * psip /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    unfold step02_cpi step02_Fpi
    field_simp [hB_ne, hM_ne, hsqrtM_ne, hsig2, hBM, hBMsig] <;> ring_nf
  have hForceScaling : step02_kw B N eta_w * step02_Fw rho Delta phis / Real.sqrt (B : ℝ)
        + step02_cpi B M eta_pi * step02_Fpi sig_pi rho Delta R_act psip
      = eta_w * rho * Delta * phis / ((B : ℝ) * Real.sqrt (N : ℝ))
        + eta_pi * rho * Delta * R_act * psip /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    rw [hFw, hFpi]
  have hForcePi : force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act := by
    unfold force_pi
    field_simp [hsig2] <;> ring_nf
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 F
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact hForceScaling
  · exact hForcePi

end V0001Cert
