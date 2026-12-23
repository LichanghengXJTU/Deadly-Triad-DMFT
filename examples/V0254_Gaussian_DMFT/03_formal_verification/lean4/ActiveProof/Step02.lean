import DMFTFoundations

noncomputable section

namespace V0254Cert

open DMFTFoundations

theorem v0254_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sB sN : ℝ) (hsB : sB ≠ 0) (hsN : sN ≠ 0)
    (gamma sig_pi eta_w eta_f : ℝ) (hsig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act k_a psi_pi : ℝ)
    (i_sp f_cur f_next psi_sp : ℝ)
    (w0 pi0 mu0 eta0 : ℝ)
    (G4 : ℝ → ℝ → ℝ → ℝ → ℝ) :
    ((dirac_eval w0 (fun yw => dirac_eval pi0 (fun ypi =>
          dirac_eval mu0 (fun ymu => dirac_eval eta0 (fun yeta =>
            G4 yw ypi ymu yeta)))) = G4 w0 pi0 mu0 eta0)
      ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
          (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s) +
              gamma * dot N w (phi s_next)))
      ∧ (sB * (eta_w / ((sB ^ 2) * sN)) =
          eta_w / (sB * sN))
      ∧ (sig_pi ^ 2 * (k_a * force_pi sig_pi rho Delta R_act * psi_pi) =
          k_a * rho * Delta * R_act * psi_pi)
      ∧ ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            (i_sp + gamma * rho * f_cur - f_next) * psi_sp =
          (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * i_sp * psi_sp
          + (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              gamma * rho * f_cur * psi_sp
          - (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * f_next * psi_sp)) := by
  have h_dirac1 :
      dirac_eval w0 (fun yw => dirac_eval pi0 (fun ypi =>
        dirac_eval mu0 (fun ymu => dirac_eval eta0 (fun yeta =>
          G4 yw ypi ymu yeta)))) =
      dirac_eval mu0 (fun ymu => dirac_eval eta0 (fun yeta =>
        G4 w0 pi0 ymu yeta)) := by
    exact eq06_dirac_embedding_elimination (Y1 := ℝ) (Y2 := ℝ)
      w0 (fun _ : ℝ => pi0)
      (fun yw ypi => dirac_eval mu0 (fun ymu =>
        dirac_eval eta0 (fun yeta => G4 yw ypi ymu yeta)))
  have h_dirac2 :
      dirac_eval mu0 (fun ymu => dirac_eval eta0 (fun yeta =>
        G4 w0 pi0 ymu yeta)) = G4 w0 pi0 mu0 eta0 := by
    exact eq06_dirac_embedding_elimination (Y1 := ℝ) (Y2 := ℝ)
      mu0 (fun _ : ℝ => eta0)
      (fun ymu yeta => G4 w0 pi0 ymu yeta)
  have h_dirac : dirac_eval w0 (fun yw => dirac_eval pi0 (fun ypi =>
      dirac_eval mu0 (fun ymu => dirac_eval eta0 (fun yeta =>
        G4 yw ypi ymu yeta)))) = G4 w0 pi0 mu0 eta0 := by
    exact h_dirac1.trans h_dirac2
  have h_td :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have h_coupling :
      sB * (eta_w / ((sB ^ 2) * sN)) = eta_w / (sB * sN) := by
    have hBsq : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
    have hBsN : sB * sN ≠ 0 := mul_ne_zero hsB hsN
    have hBsqN : sB ^ 2 * sN ≠ 0 := mul_ne_zero hBsq hsN
    field_simp [hsB, hsN, hBsq, hBsN, hBsqN]
    ring
  set ceta : ℝ := eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)) with hceta_def
  have h_force :
      sig_pi ^ 2 * (k_a * force_pi sig_pi rho Delta R_act * psi_pi) =
        k_a * rho * Delta * R_act * psi_pi := by
    have hs2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    unfold force_pi
    set X : ℝ := rho * Delta * R_act / sig_pi ^ 2 with hXdef
    have h_rearrange :
        sig_pi ^ 2 * (k_a * X * psi_pi) =
          k_a * (X * sig_pi ^ 2) * psi_pi := by
      ring
    have hX : X * sig_pi ^ 2 = rho * Delta * R_act := by
      rw [hXdef]
      exact div_mul_cancel₀ (rho * Delta * R_act) hs2
    calc
      sig_pi ^ 2 * (k_a * X * psi_pi)
          = k_a * (X * sig_pi ^ 2) * psi_pi := h_rearrange
      _ = k_a * (rho * Delta * R_act) * psi_pi := by rw [hX]
      _ = k_a * rho * Delta * R_act * psi_pi := by ring
  have h_eta :
      ceta * (i_sp + gamma * rho * f_cur - f_next) * psi_sp =
        ceta * i_sp * psi_sp + ceta * gamma * rho * f_cur * psi_sp
          - ceta * f_next * psi_sp := by
    ring
  constructor
  · exact h_dirac
  constructor
  · exact h_td
  constructor
  · exact h_coupling
  constructor
  · exact h_force
  · exact h_eta

end V0254Cert
