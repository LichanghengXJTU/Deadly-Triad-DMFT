import DMFTFoundations

noncomputable section

namespace V0139Cert

open DMFTFoundations

def Step02_cw (eta_w : ℝ) (B N : ℕ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (eta_pi : ℝ) (B M : ℕ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_kw (eta_w : ℝ) (B N : ℕ) : ℝ :=
  eta_w / Real.sqrt ((B : ℝ) * (N : ℝ))

def Step02_kpi (eta_pi : ℝ) (B M : ℕ) : ℝ :=
  eta_pi / Real.sqrt ((B : ℝ) * (M : ℝ))

def Step02_force_w (kc rho Delta phi : ℝ) : ℝ :=
  kc * rho * Delta * phi

def Step02_force_pi (ka rho Delta R_act psi sig_pi : ℝ) : ℝ :=
  ka * force_pi sig_pi rho Delta R_act * psi

def Step02_force_mu (eta_mu theta_pi theta_mu : ℝ) : ℝ :=
  eta_mu * (theta_pi - theta_mu)

def Step02_actor_residual (M : ℕ) (theta_pi psi : Vec) (a_act : ℝ) : ℝ :=
  a_act - dot M theta_pi psi / Real.sqrt (M : ℝ)

def Step02_tau_residual (m_mu m_pi : ℝ) : ℝ :=
  m_mu - m_pi

theorem v0139_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (eta_w eta_pi eta_mu gamma sig_pi : ℝ) (hsig_pi : sig_pi ≠ 0)
    (kc ka rho Delta R_act phi psi : ℝ)
    (theta_pi_s theta_mu_s : ℝ)
    (theta_pi psiVec : Vec)
    (phiVec : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (x0 : ℝ) (f1 : ℝ → ℝ) (f2 : ℝ → ℝ → ℝ)
    (Hd : ℝ → ℝ → ℝ → ℝ)
    (m_mu a_act : ℝ) :
    (dirac_eval x0 (fun x1 =>
        dirac_eval (f1 x1) (fun x2 =>
          dirac_eval (f2 x1 x2) (fun x3 => Hd x1 x2 x3)))
      = Hd x0 (f1 x0) (f2 x0 (f1 x0))) ∧
    (proj_V N phiVec w_R s + gamma * proj_V N phiVec w s_next - proj_V N phiVec w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phiVec s) + gamma * dot N w (phiVec s_next))) ∧
    (Step02_cw eta_w B N * ((B : ℝ) * Step02_force_w kc rho Delta phi) +
        Step02_cpi eta_pi B M * ((B : ℝ) * Step02_force_pi ka rho Delta R_act psi sig_pi)
      = Step02_kw eta_w B N * Real.sqrt (B : ℝ) * Step02_force_w kc rho Delta phi +
        Step02_kpi eta_pi B M * Real.sqrt (B : ℝ) *
          Step02_force_pi ka rho Delta R_act psi sig_pi) ∧
    (Step02_force_pi ka rho Delta R_act psi sig_pi =
      ka * rho * Delta * R_act * psi / (sig_pi ^ 2)) ∧
    (Step02_tau_residual m_mu (dot M theta_pi psiVec / Real.sqrt (M : ℝ)) +
        dot M theta_pi psiVec / Real.sqrt (M : ℝ) = m_mu) ∧
    (Step02_actor_residual M theta_pi psiVec a_act +
        dot M theta_pi psiVec / Real.sqrt (M : ℝ) = a_act) ∧
    (Step02_force_mu eta_mu theta_pi_s theta_mu_s =
      eta_mu * theta_pi_s - eta_mu * theta_mu_s) := by
  have hdirac :
      dirac_eval x0 (fun x1 =>
        dirac_eval (f1 x1) (fun x2 =>
          dirac_eval (f2 x1 x2) (fun x3 => Hd x1 x2 x3)))
        = Hd x0 (f1 x0) (f2 x0 (f1 x0)) := by
    rw [eq06_dirac_embedding_elimination x0 f1
      (fun x1 x2 => dirac_eval (f2 x1 x2) (fun x3 => Hd x1 x2 x3))]
    rfl
  have htd :
      proj_V N phiVec w_R s + gamma * proj_V N phiVec w s_next - proj_V N phiVec w s
        = (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phiVec s) +
              gamma * dot N w (phiVec s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phiVec w w_R s s_next
  have hBnonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hsqrtBne : Real.sqrt (B : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hBpos)
  have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hBNsqrt : Real.sqrt ((B : ℝ) * (N : ℝ)) =
      Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul hBnonneg]
  have hBMsqrt : Real.sqrt ((B : ℝ) * (M : ℝ)) =
      Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) := by
    rw [Real.sqrt_mul hBnonneg]
  have hBsqrtNne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hBne hsqrtNne
  have hBsqrtMne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hBne hsqrtMne
  have hsqrtBsqrtNne : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hsqrtBne hsqrtNne
  have hsqrtBsqrtMne : Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hsqrtBne hsqrtMne
  have hcw_eq : Step02_cw eta_w B N * (B : ℝ) = eta_w / Real.sqrt (N : ℝ) := by
    unfold Step02_cw
    field_simp [hBne, hBsqrtNne, hsqrtNne] <;> ring
  have hcpi_eq : Step02_cpi eta_pi B M * (B : ℝ) = eta_pi / Real.sqrt (M : ℝ) := by
    unfold Step02_cpi
    field_simp [hBne, hBsqrtMne, hsqrtMne] <;> ring
  have hkw_eq :
      Step02_kw eta_w B N * Real.sqrt (B : ℝ) = eta_w / Real.sqrt (N : ℝ) := by
    unfold Step02_kw
    rw [hBNsqrt]
    field_simp [hsqrtBne, hsqrtBsqrtNne, hsqrtNne] <;> ring
  have hkpi_eq :
      Step02_kpi eta_pi B M * Real.sqrt (B : ℝ) = eta_pi / Real.sqrt (M : ℝ) := by
    unfold Step02_kpi
    rw [hBMsqrt]
    field_simp [hsqrtBne, hsqrtBsqrtMne, hsqrtMne] <;> ring
  have hdrift :
      Step02_cw eta_w B N * ((B : ℝ) * Step02_force_w kc rho Delta phi) +
          Step02_cpi eta_pi B M * ((B : ℝ) * Step02_force_pi ka rho Delta R_act psi sig_pi)
        = Step02_kw eta_w B N * Real.sqrt (B : ℝ) * Step02_force_w kc rho Delta phi +
          Step02_kpi eta_pi B M * Real.sqrt (B : ℝ) *
            Step02_force_pi ka rho Delta R_act psi sig_pi := by
    calc
      Step02_cw eta_w B N * ((B : ℝ) * Step02_force_w kc rho Delta phi) +
          Step02_cpi eta_pi B M * ((B : ℝ) * Step02_force_pi ka rho Delta R_act psi sig_pi)
          = (Step02_cw eta_w B N * (B : ℝ)) * Step02_force_w kc rho Delta phi +
              (Step02_cpi eta_pi B M * (B : ℝ)) *
                Step02_force_pi ka rho Delta R_act psi sig_pi := by ring
      _ = (eta_w / Real.sqrt (N : ℝ)) * Step02_force_w kc rho Delta phi +
              (eta_pi / Real.sqrt (M : ℝ)) *
                Step02_force_pi ka rho Delta R_act psi sig_pi := by
            rw [hcw_eq, hcpi_eq]
      _ = (Step02_kw eta_w B N * Real.sqrt (B : ℝ)) *
              Step02_force_w kc rho Delta phi +
            (Step02_kpi eta_pi B M * Real.sqrt (B : ℝ)) *
              Step02_force_pi ka rho Delta R_act psi sig_pi := by
            rw [hkw_eq, hkpi_eq]
      _ = Step02_kw eta_w B N * Real.sqrt (B : ℝ) *
              Step02_force_w kc rho Delta phi +
            Step02_kpi eta_pi B M * Real.sqrt (B : ℝ) *
              Step02_force_pi ka rho Delta R_act psi sig_pi := by ring
  have hforcepi :
      Step02_force_pi ka rho Delta R_act psi sig_pi =
        ka * rho * Delta * R_act * psi / (sig_pi ^ 2) := by
    unfold Step02_force_pi force_pi
    ring_nf
  have htau :
      Step02_tau_residual m_mu (dot M theta_pi psiVec / Real.sqrt (M : ℝ)) +
          dot M theta_pi psiVec / Real.sqrt (M : ℝ) = m_mu := by
    unfold Step02_tau_residual
    ring
  have hres :
      Step02_actor_residual M theta_pi psiVec a_act +
          dot M theta_pi psiVec / Real.sqrt (M : ℝ) = a_act := by
    unfold Step02_actor_residual
    ring
  have hmu :
      Step02_force_mu eta_mu theta_pi_s theta_mu_s =
        eta_mu * theta_pi_s - eta_mu * theta_mu_s := by
    unfold Step02_force_mu
    ring
  exact And.intro hdirac
    (And.intro htd
      (And.intro hdrift
        (And.intro hforcepi
          (And.intro htau
            (And.intro hres hmu)))))

end V0139Cert
