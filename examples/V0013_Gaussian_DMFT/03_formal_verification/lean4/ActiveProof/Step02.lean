import DMFTFoundations

noncomputable section

namespace V0013Cert

open DMFTFoundations

def Step02_cw (etaw : ℝ) (B N : ℕ) : ℝ :=
  etaw / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (etapi : ℝ) (B M : ℕ) : ℝ :=
  etapi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (etaf : ℝ) (B M : ℕ) : ℝ :=
  etaf / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_Fw (fn rho Delta : ℝ) : ℝ :=
  fn * rho * Delta

def Step02_Feta (rew gamma rho fn fnext : ℝ) : ℝ :=
  rew + gamma * rho * fn - fnext

def Step02_force (cw cpi ceta Fw Fpi Feta phis psis psips : ℝ) : ℝ :=
  cw * Fw * phis + cpi * Fpi * psis + ceta * Feta * psips

def Step02_Gmu (theta_next theta_curr eta_mu : ℝ) : ℝ :=
  theta_next - theta_curr - eta_mu

theorem v0013_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ)
    (hB : Real.sqrt (B : ℝ) ≠ 0)
    (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (sig_pi : ℝ)
    (etaw etapi etaf : ℝ)
    (rho Delta Ract : ℝ)
    (rew fn fnext : ℝ)
    (phis psis psips : ℝ)
    (etaPot : ℝ) (hfn : fn = 1 + etaPot)
    (theta_mu_next theta_mu eta_mu : ℝ) (heta_mu : eta_mu = 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (Step02_Gmu theta_mu_next theta_mu eta_mu =
      theta_mu_next - theta_mu) ∧
    (Step02_force (Step02_cw etaw B N) (Step02_cpi etapi B M) (Step02_ceta etaf B M)
        (Step02_Fw fn rho Delta)
        (force_pi sig_pi rho Delta Ract)
        (Step02_Feta rew gamma rho fn fnext) phis psis psips =
      (Real.sqrt (B : ℝ) * Step02_cw etaw B N) *
          (Step02_Fw fn rho Delta * phis / Real.sqrt (B : ℝ)) +
        (Real.sqrt (B : ℝ) * Step02_cpi etapi B M) *
          (force_pi sig_pi rho Delta Ract * psis / Real.sqrt (B : ℝ)) +
        (Real.sqrt (B : ℝ) * Step02_ceta etaf B M) *
          (Step02_Feta rew gamma rho fn fnext * psips / Real.sqrt (B : ℝ))) ∧
    (Step02_cpi etapi B M * force_pi sig_pi rho Delta Ract =
      Step02_cpi etapi B M * (rho * Delta * Ract) / sig_pi ^ 2) ∧
    (Step02_Feta rew gamma rho fn fnext =
      (rew - fnext) + gamma * rho * fn) ∧
    (fn - 1 = etaPot) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold Step02_Gmu
    rw [heta_mu]
    ring
  · have hcancel : ∀ c f p : ℝ,
        (Real.sqrt (B : ℝ) * c) * (f * p / Real.sqrt (B : ℝ)) = c * f * p := by
      intro c f p
      field_simp [hB]
      ring
    unfold Step02_force
    rw [hcancel (Step02_cw etaw B N) (Step02_Fw fn rho Delta) phis,
        hcancel (Step02_cpi etapi B M) (force_pi sig_pi rho Delta Ract) psis,
        hcancel (Step02_ceta etaf B M) (Step02_Feta rew gamma rho fn fnext) psips]
  · unfold force_pi
    ring
  · unfold Step02_Feta
    ring
  · rw [hfn]
    ring

end V0013Cert

end
