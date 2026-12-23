import DMFTFoundations

noncomputable section

namespace V0180Cert

open DMFTFoundations

theorem v0180_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_w eta_pi eta_mu sig_pi rho dlt R_act x_s phi_s psi_s : ℝ)
    (P : Param3) (phi : ℕ → Vec) (w_R : Vec) (s s' : ℕ)
    (hB : (B : ℝ) ≠ 0)
    (hN : Real.sqrt (N : ℝ) ≠ 0)
    (hM : Real.sqrt (M : ℝ) ≠ 0)
    (hsig2 : sig_pi ^ 2 ≠ 0)
    {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s' - proj_V N phi P.p_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) + gamma * dot N P.p_w (phi s')))
    ∧ ((B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          ((1 + x_s / 2) * rho * dlt * phi_s)
        = eta_w / Real.sqrt (N : ℝ) * ((1 + x_s / 2) * rho * dlt * phi_s))
    ∧ ((B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((1 + x_s / 2) * force_pi sig_pi rho dlt R_act * psi_s)
        = (eta_pi / Real.sqrt (M : ℝ)) *
          ((1 + x_s / 2) * rho * dlt * R_act * psi_s / (sig_pi ^ 2)))
    ∧ (sumN M (fun j => P.p_mu j + eta_mu * (P.p_pi j - P.p_mu j))
        = sumN M (fun j => (1 - eta_mu) * P.p_mu j + eta_mu * P.p_pi j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hstep :
        dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
      exact eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    exact hstep.trans (by
      unfold dirac_eval
      rfl)
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s'
  · field_simp [hB, hN] <;> ring
  · unfold force_pi
    field_simp [hB, hM, hsig2] <;> ring
  · apply sumN_ext
    intro j hj
    ring

end V0180Cert
