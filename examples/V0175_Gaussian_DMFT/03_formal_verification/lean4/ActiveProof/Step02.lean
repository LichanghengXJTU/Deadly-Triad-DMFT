import DMFTFoundations
noncomputable section
namespace V0175Cert
open DMFTFoundations

def Step02_Fw (rho Delta phis : ℝ) : ℝ :=
  rho * Delta * phis

def Step02_Fpi (sig_pi k0 rho Delta R_act psi : ℝ) : ℝ :=
  k0 * force_pi sig_pi rho Delta R_act * psi

def Step02_cw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_kw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  Real.sqrt (B : ℝ) * Step02_cw B N eta_w

def Step02_thetaMuNext (eta_mu theta_pi theta_mu : ℝ) : ℝ :=
  theta_mu + eta_mu * (theta_pi - theta_mu)

theorem v0175_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi eta_w eta_pi eta_mu k0 rho Delta R_act psi phis : ℝ)
    (theta_pi theta_mu sigma_mu xi tau a m_pi : ℝ)
    (gamma : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (hB : 0 < B)
    (hR : a - m_pi = tau + sigma_mu * xi) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (Step02_Fpi sig_pi k0 rho Delta R_act psi =
      k0 * rho * Delta * R_act * psi / (sig_pi ^ 2)) ∧
    (((a - m_pi) - (tau + sigma_mu * xi)) = 0) ∧
    (Step02_cw B N eta_w * (B : ℝ) * Step02_Fw rho Delta phis +
        Step02_cpi B M eta_pi * (B : ℝ) *
          Step02_Fpi sig_pi k0 rho Delta R_act psi =
      Step02_kw B N eta_w * Real.sqrt (B : ℝ) * Step02_Fw rho Delta phis +
        (eta_pi / Real.sqrt (M : ℝ)) *
          Step02_Fpi sig_pi k0 rho Delta R_act psi) ∧
    (Step02_thetaMuNext eta_mu theta_pi theta_mu - theta_mu =
      eta_mu * (theta_pi - theta_mu)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · simp only [Step02_Fpi, force_pi, div_eq_mul_inv]
    ring
  · exact sub_eq_zero.mpr hR
  · have hBnonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hBmul :
        Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt hBnonneg
    have hkw :
        Step02_kw B N eta_w * Real.sqrt (B : ℝ) =
          Step02_cw B N eta_w * (B : ℝ) := by
      unfold Step02_kw
      calc
        (Real.sqrt (B : ℝ) * Step02_cw B N eta_w) * Real.sqrt (B : ℝ)
            = Step02_cw B N eta_w *
                (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) := by ring
        _ = Step02_cw B N eta_w * (B : ℝ) := by rw [hBmul]
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    have hcpi :
        Step02_cpi B M eta_pi * (B : ℝ) =
          eta_pi / Real.sqrt (M : ℝ) := by
      unfold Step02_cpi
      rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [mul_inv_rev]
      have hBB : (B : ℝ)⁻¹ * (B : ℝ) = 1 := inv_mul_cancel₀ hBne
      calc
        eta_pi * ((Real.sqrt (M : ℝ))⁻¹ * (B : ℝ)⁻¹) * (B : ℝ)
            = eta_pi * (Real.sqrt (M : ℝ))⁻¹ *
                ((B : ℝ)⁻¹ * (B : ℝ)) := by ring
        _ = eta_pi * (Real.sqrt (M : ℝ))⁻¹ * 1 := by rw [hBB]
        _ = eta_pi * (Real.sqrt (M : ℝ))⁻¹ := by ring
    rw [← hkw, hcpi]
  · unfold Step02_thetaMuNext
    ring

end V0175Cert
