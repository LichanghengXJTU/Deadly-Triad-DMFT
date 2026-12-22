import DMFTFoundations

noncomputable section

namespace V0023Cert

open DMFTFoundations

theorem v0023_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (eta_w eta_pi sig_pi sig_mu tau xi gamma kc ka rho Delta R : ℝ)
    (phi_s psi_s m_pi m_mu : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (G : ℕ → ℕ → ℝ) (t1 : ℕ) (t2 : ℕ → ℕ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B) (hsig : sig_pi ≠ 0)
    (htau : tau = m_mu - m_pi) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
        = G t1 (t2 t1))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
    ∧ ((m_mu + sig_mu * xi) - m_pi = tau + sig_mu * xi)
    ∧ ((Real.sqrt (B : ℝ) *
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
          Real.sqrt (B : ℝ) * (kc * rho * Delta * phi_s)
        = eta_w * (kc * rho * Delta * phi_s) / Real.sqrt (N : ℝ))
    ∧ ((Real.sqrt (B : ℝ) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
          Real.sqrt (B : ℝ) * (ka * force_pi sig_pi rho Delta R * psi_s)
        = eta_pi * ka * rho * Delta * R * psi_s /
            (Real.sqrt (M : ℝ) * sig_pi ^ 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hsN : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsM : Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hBreal : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hBpos)
  have hsig_sq : sig_pi ^ 2 ≠ 0 := by
    rw [pow_two]
    exact mul_ne_zero hsig hsig
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
        = G t1 (t2 t1) :=
    eq06_dirac_embedding_elimination t1 t2 G
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next -
          proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hres : (m_mu + sig_mu * xi) - m_pi = tau + sig_mu * xi := by
    rw [htau]
    ring
  have hcrit :
      (Real.sqrt (B : ℝ) *
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
          Real.sqrt (B : ℝ) * (kc * rho * Delta * phi_s)
        = eta_w * (kc * rho * Delta * phi_s) / Real.sqrt (N : ℝ) := by
    calc
      (Real.sqrt (B : ℝ) *
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
          Real.sqrt (B : ℝ) * (kc * rho * Delta * phi_s)
          = (((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * eta_w) *
              (kc * rho * Delta * phi_s)) /
              ((B : ℝ) * Real.sqrt (N : ℝ)) := by
            ring
      _ = (((B : ℝ) * eta_w) *
              (kc * rho * Delta * phi_s)) /
              ((B : ℝ) * Real.sqrt (N : ℝ)) := by
            rw [hBmul]
      _ = eta_w * (kc * rho * Delta * phi_s) / Real.sqrt (N : ℝ) := by
            field_simp [hBreal, hsN] <;> ring
  have hact :
      (Real.sqrt (B : ℝ) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
          Real.sqrt (B : ℝ) * (ka * force_pi sig_pi rho Delta R * psi_s)
        = eta_pi * ka * rho * Delta * R * psi_s /
            (Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    calc
      (Real.sqrt (B : ℝ) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
          Real.sqrt (B : ℝ) * (ka * force_pi sig_pi rho Delta R * psi_s)
          = (((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * eta_pi) *
              (ka * force_pi sig_pi rho Delta R * psi_s)) /
              ((B : ℝ) * Real.sqrt (M : ℝ)) := by
            ring
      _ = (((B : ℝ) * eta_pi) *
              (ka * force_pi sig_pi rho Delta R * psi_s)) /
              ((B : ℝ) * Real.sqrt (M : ℝ)) := by
            rw [hBmul]
      _ = eta_pi * (ka * force_pi sig_pi rho Delta R * psi_s) /
              Real.sqrt (M : ℝ) := by
            field_simp [hBreal, hsM] <;> ring
      _ = eta_pi * ka * rho * Delta * R * psi_s /
              (Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
            unfold force_pi
            field_simp [hsM, hsig_sq] <;> ring
  exact ⟨hdirac, htd, hres, hcrit, hact⟩

end V0023Cert
