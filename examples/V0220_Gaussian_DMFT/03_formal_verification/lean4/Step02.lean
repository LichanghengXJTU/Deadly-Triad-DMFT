import DMFTFoundations

noncomputable section

namespace V0220Cert

open DMFTFoundations

theorem v0220_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (eta_w eta_pi eta_mu gamma lam sig_pi sig_mu : ℝ)
    (phi : ℕ → Vec)
    (p : Param3) (w_R : Vec)
    (s s_next : ℕ)
    (rho Delta R_act psi_s m_mu m_pi xi : ℝ)
    (force_w force_pi_vec : Vec)
    (hB : (0 : ℝ) < (B : ℝ))
    (hN : (0 : ℝ) < (N : ℝ))
    (hM : (0 : ℝ) < (M : ℝ))
    (hsig : sig_pi ≠ 0) :
    dirac_eval
      (fun j => p.p_w j + (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * force_w j)
      (fun w' =>
        dirac_eval
          (fun j =>
            (1 - eta_pi * lam) * p.p_pi j
            + eta_pi * lam * p.p_mu j
            + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * force_pi_vec j)
          (fun thp' =>
            dirac_eval
              (fun j => eta_mu * p.p_pi j + (1 - eta_mu) * p.p_mu j)
              (fun thm' =>
                dot N (fun j => w' j - p.p_w j) (phi s)
                + dot M (fun j => thp' j - p.p_pi j) (phi s_next)
                + dot M (fun j => thm' j - p.p_mu j) (phi s))))
      =
    dot N
        (fun j =>
          (p.p_w j + (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * force_w j)
          - p.p_w j)
        (phi s)
      + dot M
        (fun j =>
          ((1 - eta_pi * lam) * p.p_pi j
            + eta_pi * lam * p.p_mu j
            + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * force_pi_vec j)
          - p.p_pi j)
        (phi s_next)
      + dot M
        (fun j =>
          (eta_mu * p.p_pi j + (1 - eta_mu) * p.p_mu j)
          - p.p_mu j)
        (phi s)
    ∧
    proj_V N phi w_R s + gamma * proj_V N phi p.p_w s_next - proj_V N phi p.p_w s
      =
    (Real.sqrt (N : ℝ))⁻¹ *
      (dot N (fun j => w_R j - p.p_w j) (phi s)
        + gamma * dot N p.p_w (phi s_next))
    ∧
    Real.sqrt (B : ℝ) *
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
      =
    eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
    ∧
    (B : ℝ) * Real.sqrt (M : ℝ) *
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      =
    eta_pi
    ∧
    force_pi sig_pi rho Delta R_act
      =
    rho * Delta * R_act * (1 / sig_pi ^ 2)
    ∧
    force_pi sig_pi rho Delta (m_mu + sig_mu * xi - m_pi) * psi_s
      =
    rho * Delta * ((m_mu - m_pi) + sig_mu * xi)
      * (1 / sig_pi) * (psi_s / sig_pi)
:= by
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hB
  have hBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt hB0
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hB
  have hsB : Real.sqrt (B : ℝ) ≠ 0 := by
    intro h0
    exact hBne (by simpa [h0] using hBsq.symm)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hN
  have hNsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt hN0
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := by
    intro h0
    exact hNne (by simpa [h0] using hNsq.symm)
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hM
  have hMsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
    Real.mul_self_sqrt hM0
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM
  have hsM : Real.sqrt (M : ℝ) ≠ 0 := by
    intro h0
    exact hMne (by simpa [h0] using hMsq.symm)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dirac_eval]
  · exact eq03_v0001_td_residual_decomp N gamma phi p.p_w w_R s s_next
  · have hBsq_pow : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := by
      rw [pow_two]
      exact hBsq
    have hsB2 : Real.sqrt (B : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hsB
    have hden3a : Real.sqrt (B : ℝ) ^ 2 * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hsB2 hsN
    have hden3b : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hsB hsN
    rw [← hBsq_pow]
    field_simp [hden3a, hden3b] <;> ring_nf
    rw [hBsq_pow]
    ring
  · have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsM
    field_simp [hBM] <;> ring_nf
  · rw [force_pi]
    field_simp [hsig2] <;> ring_nf
  · rw [force_pi]
    field_simp [hsig, hsig2] <;> ring_nf

end V0220Cert
