import DMFTFoundations

noncomputable section

namespace V0133Cert

open DMFTFoundations

theorem v0133_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (eta_w eta_pi eta_mu sig_pi gamma : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (phi : ℕ → Vec) (w_R : Vec) (s s_next : ℕ)
    (P : Param3)
    (theta_mu_next : Vec)
    (h_mu : ∀ j, j < M →
      theta_mu_next j = P.p_mu j + eta_mu * (P.p_pi j - P.p_mu j))
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ)
    (rho Delta R_act BDphi BDpsi : ℕ → ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s)
            + gamma * dot N P.p_w (phi s_next)))
    ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (sumN B (fun b => rho b * Delta b * BDphi b))
        + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (sumN B (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * BDpsi b))
      =
      (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
          (sumN B (fun b => rho b * Delta b * BDphi b)) / Real.sqrt (B : ℝ)
        + (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
          (sumN B (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * BDpsi b))
            / Real.sqrt (B : ℝ))
    ∧
    (sumN B (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * BDpsi b)
      = (sumN B (fun b => rho b * Delta b * R_act b * BDpsi b)) / (sig_pi ^ 2))
    ∧
    (sumN M (fun j =>
        theta_mu_next j - P.p_mu j - eta_mu * (P.p_pi j - P.p_mu j)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let G' : ℕ → ℕ → ℝ :=
      fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)
    have h := eq06_dirac_embedding_elimination t1 t2 G'
    simpa [G', dirac_eval] using h
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · have hBreal : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hsqrt_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hBreal
    have hsqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    have hscale : ∀ (c S : ℝ),
        (Real.sqrt (B : ℝ) * c) * S / Real.sqrt (B : ℝ) = c * S := by
      intro c S
      rw [div_eq_mul_inv]
      calc
        (Real.sqrt (B : ℝ) * c) * S * (Real.sqrt (B : ℝ))⁻¹
            = (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ))⁻¹) * (c * S) := by ring
        _ = c * S := by rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
    rw [hscale (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
          (sumN B (fun b => rho b * Delta b * BDphi b)),
        hscale (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
          (sumN B (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * BDpsi b))]
  · have hpt : ∀ b, b < B →
        force_pi sig_pi (rho b) (Delta b) (R_act b) * BDpsi b
          = (rho b * Delta b * R_act b * BDpsi b) * (sig_pi ^ 2)⁻¹ := by
      intro b hb
      unfold force_pi
      rw [div_eq_mul_inv]
      ring
    calc
      sumN B (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * BDpsi b)
          = sumN B (fun b => (rho b * Delta b * R_act b * BDpsi b) * (sig_pi ^ 2)⁻¹) :=
              sumN_ext B _ _ hpt
      _ = (sumN B (fun b => rho b * Delta b * R_act b * BDpsi b)) * (sig_pi ^ 2)⁻¹ :=
              sumN_scale_r B ((sig_pi ^ 2)⁻¹)
                (fun b => rho b * Delta b * R_act b * BDpsi b)
      _ = (sumN B (fun b => rho b * Delta b * R_act b * BDpsi b)) / (sig_pi ^ 2) := by
              rw [div_eq_mul_inv]
  · have hzero : ∀ j, j < M →
        theta_mu_next j - P.p_mu j - eta_mu * (P.p_pi j - P.p_mu j) = 0 := by
      intro j hj
      rw [h_mu j hj]
      ring
    calc
      sumN M (fun j =>
          theta_mu_next j - P.p_mu j - eta_mu * (P.p_pi j - P.p_mu j))
          = sumN M (fun _ => (0 : ℝ)) :=
              sumN_ext M _ _ hzero
      _ = 0 := sumN_zero M

end V0133Cert
