import DMFTFoundations

noncomputable section

namespace V0120Cert

open DMFTFoundations

def Step02_cw (eta_w : ℝ) (B : ℝ) (N : ℕ) : ℝ :=
  eta_w / (B * Real.sqrt (N : ℝ))

def Step02_cpi (eta_pi : ℝ) (B : ℝ) (M : ℕ) : ℝ :=
  eta_pi / (B * Real.sqrt (M : ℝ))

def Step02_kw (eta_w : ℝ) (B : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt B * Step02_cw eta_w B N

def Step02_Fw (f_star rho Delta phiVal : ℝ) : ℝ :=
  f_star * rho * Delta * phiVal

def Step02_Fpi (sig_pi f_star rho Delta R_act psiVal : ℝ) : ℝ :=
  f_star * force_pi sig_pi rho Delta R_act * psiVal

theorem v0120_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hBpos : (0 : ℝ) < (B : ℝ))
    (gamma sig_pi eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ)
    (f_star rho Delta R_act phiVal psiVal : ℝ)
    (a_val m_pi_val m_mu_val : ℝ)
    (G : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval s (fun x =>
        dirac_eval s_next (fun y =>
          dirac_eval (x + y) (fun z => G x y z))) = G s s_next (s + s_next))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
    ∧ (Step02_cw eta_w (B : ℝ) N * Step02_Fw f_star rho Delta phiVal +
        Step02_cpi eta_pi (B : ℝ) M *
          Step02_Fpi sig_pi f_star rho Delta R_act psiVal =
       Step02_kw eta_w (B : ℝ) N *
          (Step02_Fw f_star rho Delta phiVal / Real.sqrt (B : ℝ)) +
        Step02_cpi eta_pi (B : ℝ) M *
          (f_star * force_pi sig_pi rho Delta R_act * psiVal))
    ∧ (dirac_eval (m_mu_val - m_pi_val)
          (fun tauVal => (a_val - m_pi_val) - tauVal) = a_val - m_mu_val) := by
  constructor
  · have hFirst := eq06_dirac_embedding_elimination s (fun _ : ℕ => s_next)
        (fun x y => dirac_eval (x + y) (fun z => G x y z))
    simpa only [dirac_eval] using hFirst
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · have hBsqrt_ne : Real.sqrt (B : ℝ) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hBpos)
        have hcancel {x y z : ℝ} (hx : x ≠ 0) :
            (x * y) * (z / x) = y * z := by
          field_simp [hx] <;> ring
        have hterm :
            Step02_kw eta_w (B : ℝ) N *
              (Step02_Fw f_star rho Delta phiVal / Real.sqrt (B : ℝ)) =
            Step02_cw eta_w (B : ℝ) N * Step02_Fw f_star rho Delta phiVal := by
          unfold Step02_kw
          exact hcancel hBsqrt_ne
        rw [← hterm]
        simp [Step02_Fpi]
      · have htau : (a_val - m_pi_val) - (m_mu_val - m_pi_val) = a_val - m_mu_val := by
          ring
        simpa only [dirac_eval] using htau

end V0120Cert
