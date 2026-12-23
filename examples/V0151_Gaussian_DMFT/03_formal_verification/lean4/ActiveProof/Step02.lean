import DMFTFoundations

noncomputable section

namespace V0151Cert

open DMFTFoundations

theorem v0151_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ) (hB : 0 < B) (hN : 0 < N) (hM : 0 < M)
    (gamma : ℝ) (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu theta_mu_next : Vec)
    (s s_next : ℕ)
    (r_act sig_pi sig_mu rho Delta R_act fstar eta_w eta_pi eta_mu : ℝ)
    (phi_scalar psi_scalar : ℝ)
    (a m_pi m_mu xi : ℝ)
    (hsig_pi : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (r_act + gamma * proj_V N phi w s_next - proj_V N phi w s =
      r_act + (Real.sqrt (N : ℝ))⁻¹ *
        (gamma * dot N w (phi s_next) - dot N w (phi s))) ∧
    ((a - m_mu = sig_mu * xi) → (a - m_pi = (m_mu - m_pi) + sig_mu * xi)) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta * phi_scalar) +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (fstar * force_pi sig_pi rho Delta R_act * psi_scalar) =
      (eta_w * rho * Delta * phi_scalar) / ((B : ℝ) * Real.sqrt (N : ℝ)) +
        (eta_pi * fstar * rho * Delta * R_act * psi_scalar) /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (dot M (fun j => theta_mu_next j - theta_mu j) (psi s) -
        eta_mu * (dot M theta_pi (psi s) - dot M theta_mu (psi s)) =
      dot M (fun j => (theta_mu_next j - theta_mu j) -
        eta_mu * (theta_pi j - theta_mu j)) (psi s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold proj_V
    ring
  · intro h
    linarith
  · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hNpos)
    have hMsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hMpos)
    have hBN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hBne hNsqrt_ne
    have hBM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBne hMsqrt_ne
    have hsig2_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig_pi
    have hBM_sig2_ne : (B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2 ≠ 0 :=
      mul_ne_zero hBM_ne hsig2_ne
    unfold force_pi
    field_simp [hBN_ne, hBM_ne, hBM_sig2_ne, hsig_pi, hsig2_ne]
    ring
  · calc
      dot M (fun j => theta_mu_next j - theta_mu j) (psi s) -
          eta_mu * (dot M theta_pi (psi s) - dot M theta_mu (psi s)) =
          dot M (fun j => theta_mu_next j - theta_mu j) (psi s) -
          eta_mu * dot M (fun j => theta_pi j - theta_mu j) (psi s) := by
            rw [← dot_sub_l]
      _ = dot M (fun j => theta_mu_next j - theta_mu j) (psi s) -
          dot M (fun j => eta_mu * (theta_pi j - theta_mu j)) (psi s) := by
            rw [← dot_scale_l]
      _ = dot M (fun j => (theta_mu_next j - theta_mu j) -
          eta_mu * (theta_pi j - theta_mu j)) (psi s) := by
            rw [← dot_sub_l]

end V0151Cert
