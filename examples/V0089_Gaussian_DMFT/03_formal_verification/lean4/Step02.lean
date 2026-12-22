import DMFTFoundations

noncomputable section

namespace V0089Cert

open DMFTFoundations

def step02_force_w (kc rho Delta phi_s : ℝ) : ℝ :=
  kc * rho * Delta * phi_s

def step02_force_pi (ka sig_pi rho Delta R_act psi_s : ℝ) : ℝ :=
  ka * force_pi sig_pi rho Delta R_act * psi_s

def step02_m_pi (M : ℕ) (theta_pi : Vec) (psi : Vec) : ℝ :=
  (Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi psi

def step02_m_mu (M : ℕ) (b_mu : ℝ) (theta_mu : Vec) (psi : Vec) : ℝ :=
  b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M theta_mu psi

theorem v0089_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi eta_w eta_pi kc ka rho Delta R_act phi_s psi_s a_val b_mu : ℝ)
    (h_sig_pi : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R theta_pi theta_mu psi : Vec) (s s_next : ℕ) :
    (dirac_eval s
        (fun y1 : ℕ =>
          dirac_eval ((y1 : ℝ) + (s_next : ℝ))
            (fun y2 : ℝ => y2 + (y1 : ℝ)))
        = ((s : ℝ) + (s_next : ℝ)) + (s : ℝ)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) *
        step02_force_w kc rho Delta phi_s =
      (eta_w / Real.sqrt (N : ℝ)) *
        step02_force_w kc rho Delta phi_s) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) *
        step02_force_pi ka sig_pi rho Delta R_act psi_s =
      (eta_pi / Real.sqrt (M : ℝ)) *
        step02_force_pi ka sig_pi rho Delta R_act psi_s) ∧
    (sig_pi ^ 2 * step02_force_pi ka sig_pi rho Delta R_act psi_s =
      ka * rho * Delta * R_act * psi_s) ∧
    ((a_val - step02_m_pi M theta_pi psi) -
        (step02_m_mu M b_mu theta_mu psi - step02_m_pi M theta_pi psi) =
      a_val - step02_m_mu M b_mu theta_mu psi) ∧
    (step02_m_mu M b_mu theta_mu psi - step02_m_pi M theta_pi psi =
      b_mu + (Real.sqrt (M : ℝ))⁻¹ *
        dot M (fun j => theta_mu j - theta_pi j) psi) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsqrtM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hBsqrtN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hBne hsqrtN
  have hBsqrtM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsqrtM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℝ)
      s (fun y : ℕ => (y : ℝ) + (s_next : ℝ))
      (fun y1 : ℕ => fun y2 : ℝ => y2 + (y1 : ℝ))
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · field_simp [hBsqrtN, hsqrtN]
    ring
  · field_simp [hBsqrtM, hsqrtM]
    ring
  · have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 h_sig_pi
    calc
      sig_pi ^ 2 * step02_force_pi ka sig_pi rho Delta R_act psi_s
          = sig_pi ^ 2 * (ka * (rho * Delta * R_act / (sig_pi ^ 2)) * psi_s) := by
               dsimp [step02_force_pi, force_pi]
      _ = sig_pi ^ 2 * (ka * ((rho * Delta * R_act) * (sig_pi ^ 2)⁻¹) * psi_s) := by
               rw [div_eq_mul_inv]
      _ = (sig_pi ^ 2 * (sig_pi ^ 2)⁻¹) * (ka * rho * Delta * R_act * psi_s) := by
               ring
      _ = ka * rho * Delta * R_act * psi_s := by
               rw [mul_inv_cancel₀ hsig2]
               ring
  · ring
  · unfold step02_m_mu step02_m_pi
    rw [dot_sub_l M theta_mu theta_pi psi]
    ring

end V0089Cert
