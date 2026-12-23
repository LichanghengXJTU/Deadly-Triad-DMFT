import DMFTFoundations
noncomputable section
namespace V0142Cert
open DMFTFoundations

theorem v0142_step02_dirac_embedding_and_td_decomp
    (Y1 Y2 : Type*) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (B : ℕ) (sN sM : ℝ) (hB : (B : ℝ) ≠ 0) (hsN : sN ≠ 0) (hsM : sM ≠ 0)
    (eta_w eta_pi eta_mu k_c k_a rho_w Delta_w phi_w rho_pi Delta_pi R_pi psi sig_pi theta_pi theta_mu : ℝ)
    (h_sigpi : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * sN)) * (k_c * rho_w * Delta_w * phi_w) =
      eta_w * k_c * rho_w * Delta_w * phi_w / ((B : ℝ) * sN)) ∧
    ((eta_pi / ((B : ℝ) * sM)) * (k_a * force_pi sig_pi rho_pi Delta_pi R_pi * psi) =
      eta_pi * k_a * rho_pi * Delta_pi * R_pi * psi / ((B : ℝ) * sM * sig_pi ^ 2)) ∧
    (eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu) := by
  have hdenN : (B : ℝ) * sN ≠ 0 := mul_ne_zero hB hsN
  have hdenM : (B : ℝ) * sM ≠ 0 := mul_ne_zero hB hsM
  have hsig2 : sig_pi ^ 2 ≠ 0 := by
    rw [pow_two]
    exact mul_ne_zero h_sigpi h_sigpi
  have hdenMsig : ((B : ℝ) * sM) * sig_pi ^ 2 ≠ 0 := mul_ne_zero hdenM hsig2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · field_simp [hB, hsN, hdenN] <;> ring
  · unfold force_pi
    field_simp [hB, hsM, hsig2, hdenM, hdenMsig] <;> ring
  · ring
end V0142Cert
