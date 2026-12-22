import DMFTFoundations

noncomputable section

namespace V0081Cert

open DMFTFoundations

theorem v0081_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hB : 0 < B)
    (sB sN sM : ℝ) (hsB : sB ≠ 0) (hBsq : sB * sB = (B : ℝ))
    (hsN : sN ≠ 0) (hsM : sM ≠ 0)
    (gamma sig_pi eta_w eta_pi eta_f rho kc k_a Delta R_act i_sp psiVal : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (psi : ℕ → Vec) (psi_prime : Vec)
    (w w_R : Vec) (s s_next : ℕ)
    (theta_pi theta_mu eta : Vec)
    (G : Vec → Vec → Vec → Vec → ℝ) :
    dirac_eval w (fun w1 =>
        dirac_eval theta_pi (fun th1 =>
          dirac_eval theta_mu (fun mu1 =>
            dirac_eval eta (fun eta1 => G w1 th1 mu1 eta1)))) =
      G w theta_pi theta_mu eta ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) ∧
    sB * (eta_w / ((B : ℝ) * sN)) * (rho * kc * Delta) =
      (eta_w / (sB * sN)) * (rho * kc * Delta) ∧
    (eta_pi / ((B : ℝ) * sM)) *
        (force_pi sig_pi rho Delta R_act * k_a) =
      eta_pi * rho * k_a * Delta * R_act /
        ((B : ℝ) * sM * sig_pi ^ 2) ∧
    (eta_f / ((B : ℝ) * sM)) *
          (i_sp + gamma * rho * (1 + dot M eta (psi s) / sM) -
            (1 + dot M eta psi_prime / sM)) * psiVal =
      (eta_f * psiVal / ((B : ℝ) * sM)) *
        (i_sp + (gamma * rho - 1) +
          (gamma * rho * dot M eta (psi s) - dot M eta psi_prime) /
            sM) := by
  have hBne : (B : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hB)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [dirac_eval]
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hcoefB : sB * (eta_w / ((B : ℝ) * sN)) =
          eta_w / (sB * sN) := by
      field_simp [hBne, hsB, hsN]
      rw [← hBsq]
      ring
    exact congrArg (fun c => c * (rho * kc * Delta)) hcoefB
  · unfold force_pi
    field_simp [hBne, hsM, hsig2]
    ring
  · field_simp [hBne, hsM]
    ring

end V0081Cert
