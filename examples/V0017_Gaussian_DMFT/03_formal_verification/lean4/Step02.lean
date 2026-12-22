import DMFTFoundations

noncomputable section

namespace V0017Cert

open DMFTFoundations

def step02_kw (eta_w sB sN : ℝ) : ℝ := eta_w / (sB * sN)

def step02_cw (eta_w B sN : ℝ) : ℝ := eta_w / (B * sN)

def step02_cpi (eta_pi B sM : ℝ) : ℝ := eta_pi / (B * sM)

def step02_force_pi_scaled (cpi sig_pi rho Delta R_act psi : ℝ) : ℝ :=
  cpi * force_pi sig_pi rho Delta R_act * psi

theorem v0017_step02_dirac_embedding_and_td_decomp
    (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (sB sN sM eta_w eta_pi sig_pi rho Delta_b phib psib R_act : ℝ)
    (Delta_d tau_d omega_d : ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (hsB : sB ≠ 0) (hsN : sN ≠ 0) (hsM : sM ≠ 0) (hsig_pi : sig_pi ≠ 0) :
    (dirac_eval Delta_d
        (fun x => dirac_eval tau_d
          (fun y => dirac_eval omega_d (fun z => G x y z)))
      = G Delta_d tau_d omega_d) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (step02_kw eta_w sB sN = sB * step02_cw eta_w (sB * sB) sN) ∧
    (step02_kw eta_w sB sN +
        (step02_kw eta_w sB sN / sB) * rho * Delta_b * phib +
        step02_force_pi_scaled (step02_cpi eta_pi (sB * sB) sM)
          sig_pi rho Delta_b R_act psib =
      eta_w / (sB * sN) +
        eta_w * rho * Delta_b * phib / ((sB * sB) * sN) +
        eta_pi * rho * Delta_b * R_act * psib /
          ((sB * sB) * sM * sig_pi ^ 2)) := by
  have hdirac : dirac_eval Delta_d
      (fun x => dirac_eval tau_d
        (fun y => dirac_eval omega_d (fun z => G x y z))) =
      G Delta_d tau_d omega_d := by
    have hinner : ∀ x : ℝ,
        dirac_eval tau_d (fun y => dirac_eval omega_d (fun z => G x y z)) =
          G x tau_d omega_d := by
      intro x
      exact eq06_dirac_embedding_elimination tau_d (fun _ : ℝ => omega_d)
        (fun y z => G x y z)
    unfold dirac_eval
    exact hinner Delta_d
  have htd : proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hBden : sB * sB ≠ 0 := mul_ne_zero hsB hsB
  have hsB_sN : sB * sN ≠ 0 := mul_ne_zero hsB hsN
  have hsBsN : (sB * sB) * sN ≠ 0 := mul_ne_zero hBden hsN
  have hsBsM : (sB * sB) * sM ≠ 0 := mul_ne_zero hBden hsM
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig_pi
  have hden3 : (sB * sB) * sM * sig_pi ^ 2 ≠ 0 := mul_ne_zero hsBsM hsig2
  have hkw : step02_kw eta_w sB sN = sB * step02_cw eta_w (sB * sB) sN := by
    unfold step02_kw step02_cw
    field_simp [hsB, hsN, hsB_sN, hsBsN]
    ring
  have hscaling :
      step02_kw eta_w sB sN +
          (step02_kw eta_w sB sN / sB) * rho * Delta_b * phib +
          step02_force_pi_scaled (step02_cpi eta_pi (sB * sB) sM)
            sig_pi rho Delta_b R_act psib =
        eta_w / (sB * sN) +
          eta_w * rho * Delta_b * phib / ((sB * sB) * sN) +
          eta_pi * rho * Delta_b * R_act * psib /
            ((sB * sB) * sM * sig_pi ^ 2) := by
    unfold step02_kw step02_force_pi_scaled step02_cpi force_pi
    field_simp [hsB, hsN, hsM, hsig_pi, hBden, hsB_sN, hsBsN, hsBsM, hsig2, hden3]
    ring
  exact ⟨hdirac, htd, hkw, hscaling⟩

end V0017Cert
