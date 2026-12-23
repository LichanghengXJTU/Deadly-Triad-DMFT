import DMFTFoundations

noncomputable section

namespace V0179Cert

open DMFTFoundations

def step02_kc (x : ℝ) : ℝ := 1 + x / 2

def step02_force_w (c_w k_c rho Delta phi_val : ℝ) : ℝ :=
  c_w * k_c * rho * Delta * phi_val

def step02_force_pi (c_pi k_a rho Delta R_act psi_val sig_pi : ℝ) : ℝ :=
  c_pi * k_a * rho * Delta * (R_act / sig_pi ^ 2) * psi_val

def step02_force_mu (eta_mu theta_pi theta_mu : ℝ) : ℝ :=
  eta_mu * (theta_pi - theta_mu)

def step02_Delta (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (r : ℝ) (w : Vec) (s s_next : ℕ) : ℝ :=
  r + gamma * proj_V N phi w s_next - proj_V N phi w s

def step02_R (a m_pi : ℝ) : ℝ := a - m_pi

def step02_tau (m_mu m_pi : ℝ) : ℝ := m_mu - m_pi

theorem v0179_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi sig_mu eta_w eta_pi eta_mu x_s : ℝ)
    (hsig_pi : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ) (r : ℝ)
    (rho Delta R_act psi_val phi_val theta_pi theta_mu : ℝ)
    (a m_pi m_mu : ℝ)
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (c_w c_pi : ℝ)
    (hcw : c_w = eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (hcpi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (F_w_b : ℕ → ℝ)
    (hF_w : ∀ b, b < B → F_w_b b = step02_force_w c_w (step02_kc x_s) rho Delta phi_val) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (step02_Delta N gamma phi r w s s_next =
      r + (Real.sqrt (N : ℝ))⁻¹ * (gamma * dot N w (phi s_next) - dot N w (phi s))) ∧
    (step02_force_w c_w (step02_kc x_s) rho Delta phi_val =
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (1 + x_s / 2) * rho * Delta * phi_val) ∧
    (step02_force_pi c_pi (1 : ℝ) rho Delta R_act psi_val sig_pi =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * rho * Delta * (R_act / sig_pi ^ 2) * psi_val) ∧
    (step02_force_mu eta_mu theta_pi theta_mu = eta_mu * theta_pi - eta_mu * theta_mu) ∧
    (sumN B F_w_b =
      (c_w * (1 + x_s / 2) * rho * Delta * phi_val) * sumN B (fun _ => (1 : ℝ))) ∧
    (step02_R a m_pi - step02_tau m_mu m_pi = a - m_mu) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold step02_Delta proj_V
    ring
  · unfold step02_force_w step02_kc
    rw [hcw]
  · unfold step02_force_pi
    rw [hcpi]
    rw [mul_one]
  · unfold step02_force_mu
    ring
  · have hforce : step02_force_w c_w (step02_kc x_s) rho Delta phi_val =
        c_w * (1 + x_s / 2) * rho * Delta * phi_val := by
      unfold step02_force_w step02_kc
      rfl
    have hconst : ∀ i, i < B → F_w_b i = c_w * (1 + x_s / 2) * rho * Delta * phi_val := by
      intro i hi
      exact (hF_w i hi).trans hforce
    have hsum : sumN B F_w_b =
        sumN B (fun _ => c_w * (1 + x_s / 2) * rho * Delta * phi_val) :=
      sumN_ext B F_w_b (fun _ => c_w * (1 + x_s / 2) * rho * Delta * phi_val) hconst
    have hscale : sumN B (fun _ => c_w * (1 + x_s / 2) * rho * Delta * phi_val) =
        (c_w * (1 + x_s / 2) * rho * Delta * phi_val) * sumN B (fun _ => (1 : ℝ)) := by
      have h := sumN_scale_l B (c_w * (1 + x_s / 2) * rho * Delta * phi_val) (fun _ => (1 : ℝ))
      have hfun : (fun i : ℕ => (c_w * (1 + x_s / 2) * rho * Delta * phi_val) * (fun _ : ℕ => (1 : ℝ)) i) =
          (fun i : ℕ => c_w * (1 + x_s / 2) * rho * Delta * phi_val) := by
        funext i
        rw [mul_one]
      rw [hfun] at h
      exact h
    exact hsum.trans hscale
  · unfold step02_R step02_tau
    ring

end V0179Cert
