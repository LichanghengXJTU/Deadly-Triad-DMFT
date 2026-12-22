import DMFTFoundations

noncomputable section

namespace V0042Cert

open DMFTFoundations

theorem v0042_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi eta_mu sig_pi : ℝ)
    (h_sig_pi : sig_pi ≠ 0)
    (h_eta_mu : eta_mu = 0)
    (w w_R theta_pi theta_mu : Vec)
    (phi : ℕ → Vec) (psi_s : Vec) (s s_next : ℕ)
    (dirac_obs : Vec → Vec → Vec → ℝ)
    (rho Delta phi_val R_act : ℝ)
    (m_mu m_pi b_mu tau : ℝ)
    (h_tau : tau = m_mu - m_pi)
    (rho_seq Delta_seq phi_seq R_seq : ℕ → ℝ) :
    (dirac_eval w (fun w' => dirac_eval theta_pi (fun tp' =>
      dirac_eval theta_mu (fun tm' => dirac_obs w' tp' tm'))) =
        dirac_obs w theta_pi theta_mu) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta * phi_val) =
      eta_w * rho * Delta * phi_val / ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi rho Delta R_act =
      eta_pi * rho * Delta * R_act /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    ((tau - b_mu -
        (Real.sqrt (M : ℝ))⁻¹ * dot M (fun j => theta_mu j - theta_pi j) psi_s) =
      (m_mu - b_mu - (Real.sqrt (M : ℝ))⁻¹ * dot M theta_mu psi_s) -
        (m_pi - (Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi psi_s)) ∧
    (eta_mu / ((B : ℝ) * Real.sqrt (M : ℝ)) = 0) ∧
    (sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (rho_seq b * Delta_seq b * phi_seq b)) =
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        sumN B (fun b => rho_seq b * Delta_seq b * phi_seq b)) ∧
    (sumN B (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi (rho_seq b) (Delta_seq b) (R_seq b)) =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        sumN B (fun b => force_pi sig_pi (rho_seq b) (Delta_seq b) (R_seq b))) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMpos
  have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := by
    intro hz
    have hs : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNnn
    rw [hz] at hs
    have hNzero : (N : ℝ) = 0 := by
      simpa using hs.symm
    linarith
  have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 := by
    intro hz
    have hs : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMnn
    rw [hz] at hs
    have hMzero : (M : ℝ) = 0 := by
      simpa using hs.symm
    linarith
  have hBsqrtN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hBne hsqrtN_ne
  have hBsqrtM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hBne hsqrtM_ne
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 h_sig_pi
  have hden_pi : (B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2 ≠ 0 :=
    mul_ne_zero hBsqrtM_ne hsig2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := eq06_dirac_embedding_elimination
        (Y1 := Vec) (Y2 := Vec)
        (t1 := w)
        (t2 := fun (_ : Vec) => theta_pi)
        (G := fun (w' tp' : Vec) =>
          dirac_eval theta_mu (fun tm' => dirac_obs w' tp' tm'))
    simpa [dirac_eval] using h
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · field_simp [hBne, hsqrtN_ne, hBsqrtN_ne]
    ring
  · unfold force_pi
    field_simp [hBne, hsqrtM_ne, hsig2, hBsqrtM_ne, hden_pi]
    ring
  · rw [h_tau, dot_sub_l M theta_mu theta_pi psi_s]
    ring
  · simp [h_eta_mu]
  · exact sumN_scale_l B (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
      (fun b => rho_seq b * Delta_seq b * phi_seq b)
  · exact sumN_scale_l B (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      (fun b => force_pi sig_pi (rho_seq b) (Delta_seq b) (R_seq b))

end V0042Cert

end
