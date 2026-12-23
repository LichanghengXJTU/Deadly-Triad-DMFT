import DMFTFoundations

noncomputable section

namespace V0181Cert

open DMFTFoundations

theorem v0181_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi sig_mu xi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act k_c k_a : ℝ)
    (eta_w eta_pi : ℝ)
    (t1 : ℕ) (t2 t3 : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℝ)
    (m_mu m_pi : ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hsqrtN : Real.sqrt (N : ℝ) ≠ 0)
    (hsqrtM : Real.sqrt (M : ℝ) ≠ 0) :
    (dirac_eval t1
      (fun y1 =>
        dirac_eval (t2 y1)
          (fun y2 =>
            dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act =
      (1 / sig_pi ^ 2) * (rho * Delta * R_act)) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) =
      eta_w / Real.sqrt (N : ℝ)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) =
      eta_pi / Real.sqrt (M : ℝ)) ∧
    ((((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ)) * k_c * rho * Delta) =
      ((eta_w / Real.sqrt (N : ℝ)) * k_c * rho * Delta)) ∧
    (((((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ)) *
        k_a * rho * Delta * R_act) / sig_pi ^ 2) =
      (((eta_pi / Real.sqrt (M : ℝ)) * k_a * rho * Delta * R_act) /
        sig_pi ^ 2)) ∧
    (((m_mu + sig_mu * xi) - m_pi) =
      ((m_mu - m_pi) + sig_mu * xi)) := by
  have hdirac :
      dirac_eval t1
        (fun y1 =>
          dirac_eval (t2 y1)
            (fun y2 =>
              dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 (t2 t1)) := by
    simp [dirac_eval]
  have htd :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hforce_pi :
      force_pi sig_pi rho Delta R_act =
        (1 / sig_pi ^ 2) * (rho * Delta * R_act) := by
    unfold force_pi
    ring
  have hBsN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := by
    exact mul_ne_zero hB hsqrtN
  have hcw :
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) =
        eta_w / Real.sqrt (N : ℝ) := by
    field_simp [hBsN, hsqrtN]
    ring
  have hBsM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := by
    exact mul_ne_zero hB hsqrtM
  have hcpi :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) =
        eta_pi / Real.sqrt (M : ℝ) := by
    field_simp [hBsM, hsqrtM]
    ring
  have hforce_w :
      (((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ)) *
          k_c * rho * Delta) =
        ((eta_w / Real.sqrt (N : ℝ)) * k_c * rho * Delta) := by
    rw [hcw]
  have hforce_pi_batch :
      (((((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ)) *
          k_a * rho * Delta * R_act) / sig_pi ^ 2) =
        (((eta_pi / Real.sqrt (M : ℝ)) * k_a * rho * Delta * R_act) /
          sig_pi ^ 2)) := by
    rw [hcpi]
  have hres :
      (((m_mu + sig_mu * xi) - m_pi) =
        ((m_mu - m_pi) + sig_mu * xi)) := by
    ring
  exact ⟨hdirac, htd, hforce_pi, hcw, hcpi, hforce_w,
    hforce_pi_batch, hres⟩

end V0181Cert
