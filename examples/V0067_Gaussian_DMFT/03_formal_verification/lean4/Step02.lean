import DMFTFoundations

noncomputable section

namespace V0067Cert

open DMFTFoundations

theorem v0067_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi eta_mu sig_pi rho Deltaval R_act phis psis b_mu : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi psi : ℕ → Vec) (w w_R : Vec)
    (theta_pi theta_mu : ℕ → Vec)
    (s s_next n : ℕ)
    (G : Vec → Vec → Vec → ℝ)
    (w_next theta_pi_next theta_mu_next : Vec)
    (eps : ℝ) (heps : eps = 1 / 4)
    (hrho0 : 0 < rho) (hrho_le : rho ≤ 1 / (1 - eps))
    (heta_mu : eta_mu = 0) :
    dirac_eval w_next
        (fun w' => dirac_eval theta_pi_next
          (fun thp' => dirac_eval theta_mu_next (fun thm' => G w' thp' thm')))
      = G w_next theta_pi_next theta_mu_next
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    (eta_w * rho * Deltaval * phis / ((B : ℝ) * Real.sqrt (N : ℝ)) =
      (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
          rho * Deltaval * phis / Real.sqrt (B : ℝ))
    ∧
    ((eta_pi * rho * R_act * psis) /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          force_pi sig_pi rho 1 R_act * psis)
    ∧
    ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M (theta_mu n) (psi s)) -
        (Real.sqrt (M : ℝ))⁻¹ * dot M (theta_pi n) (psi s) =
      b_mu + (Real.sqrt (M : ℝ))⁻¹ *
        dot M (fun j => theta_mu n j - theta_pi n j) (psi s))
    ∧
    (eta_mu / ((B : ℝ) * Real.sqrt (M : ℝ)) = 0)
    ∧
    (0 < rho ∧ rho ≤ (4 : ℝ) / 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hsqrtBne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hBpos)
  have hBsqrtNne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hBne hsqrtNne
  have hBsqrtMne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsqrtMne
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval w_next
          (fun w' => dirac_eval theta_pi_next
            (fun thp' => dirac_eval theta_mu_next (fun thm' => G w' thp' thm')))
          = dirac_eval theta_pi_next
              (fun thp' => dirac_eval theta_mu_next (fun thm' => G w_next thp' thm')) := by
            exact eq06_dirac_embedding_elimination (Y1 := Vec) (Y2 := Vec)
              w_next (fun _ : Vec => theta_pi_next)
              (fun w' thp' => dirac_eval theta_mu_next (fun thm' => G w' thp' thm'))
      _ = G w_next theta_pi_next theta_mu_next := by
            exact eq06_dirac_embedding_elimination (Y1 := Vec) (Y2 := Vec)
              theta_pi_next (fun _ : Vec => theta_mu_next)
              (fun thp' thm' => G w_next thp' thm')
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [← div_mul_eq_mul_div (eta_w * rho * Deltaval) ((B : ℝ) * Real.sqrt (N : ℝ)) phis]
    rw [← div_mul_eq_mul_div ((Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) * rho * Deltaval) (Real.sqrt (B : ℝ)) phis]
    have hbase : (eta_w * rho * Deltaval) / ((B : ℝ) * Real.sqrt (N : ℝ)) =
        (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
            rho * Deltaval / Real.sqrt (B : ℝ) := by
      field_simp [hBne, hsqrtNne, hBsqrtNne, hsqrtBne]
      ring_nf
    exact congrArg (fun x => x * phis) hbase
  · unfold force_pi
    rw [← div_mul_eq_mul_div (eta_pi * rho * R_act) ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) psis]
    have hbase : (eta_pi * rho * R_act) / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) =
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            (rho * 1 * R_act / sig_pi ^ 2) := by
      field_simp [hBne, hsqrtMne, hBsqrtMne, hsig2]
      ring_nf
    exact congrArg (fun x => x * psis) hbase
  · rw [dot_sub_l M (theta_mu n) (theta_pi n) (psi s)]
    ring_nf
  · rw [heta_mu]
    simp
  · refine ⟨hrho0, ?_⟩
    have h := hrho_le
    rw [heps] at h
    have hnum : (1 : ℝ) / (1 - (1 : ℝ) / 4) = (4 : ℝ) / 3 := by norm_num
    rw [hnum] at h
    exact h

end V0067Cert

end
