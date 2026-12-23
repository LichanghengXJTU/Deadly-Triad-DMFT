import DMFTFoundations

noncomputable section

namespace V0251Cert

open DMFTFoundations

theorem v0251_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (sB sN sM : ℝ) (hsB : sB ≠ 0) (hsN : sN ≠ 0) (hsM : sM ≠ 0)
    (hBne : (B : ℝ) ≠ 0) (hBsq : sB ^ 2 = (B : ℝ))
    (eta_w eta_pi sig_pi lambda gamma : ℝ)
    (w w_R : Vec) (phi psi : ℕ → Vec) (s s_next : ℕ)
    (rho Delta R_act kzero fstar phi_scalar psi_scalar : ℝ)
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (sB * (eta_w / ((B : ℝ) * sN)) = eta_w / (sB * sN)) ∧
    (sB * (eta_pi / ((B : ℝ) * sM)) = eta_pi / (sB * sM)) ∧
    ((eta_w / sN) * (fstar * rho * Delta * phi_scalar) =
      sB * (sB * (eta_w / ((B : ℝ) * sN))) *
        (fstar * rho * Delta * phi_scalar)) ∧
    ((eta_pi / sM) * (kzero * force_pi sig_pi rho Delta R_act * psi_scalar) =
      sB * (sB * (eta_pi / ((B : ℝ) * sM))) *
        (kzero * force_pi sig_pi rho Delta R_act * psi_scalar)) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2)) := by
  have hdirac := eq06_dirac_embedding_elimination t1 t2 G
  have htd := eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hsB2 : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
  have hsBsN : sB * sN ≠ 0 := mul_ne_zero hsB hsN
  have hsBsM : sB * sM ≠ 0 := mul_ne_zero hsB hsM
  have hsB2sN : sB ^ 2 * sN ≠ 0 := mul_ne_zero hsB2 hsN
  have hsB2sM : sB ^ 2 * sM ≠ 0 := mul_ne_zero hsB2 hsM
  have hkw : sB * (eta_w / ((B : ℝ) * sN)) = eta_w / (sB * sN) := by
    rw [← hBsq]
    field_simp [hsB, hsN, hsB2, hsBsN, hsB2sN]
    ring
  have hkpi : sB * (eta_pi / ((B : ℝ) * sM)) = eta_pi / (sB * sM) := by
    rw [← hBsq]
    field_simp [hsB, hsM, hsB2, hsBsM, hsB2sM]
    ring
  have hcoef_w : eta_w / sN = sB * (sB * (eta_w / ((B : ℝ) * sN))) := by
    rw [← hBsq]
    field_simp [hsN, hsB2sN]
    ring
  have hcoef_pi : eta_pi / sM = sB * (sB * (eta_pi / ((B : ℝ) * sM))) := by
    rw [← hBsq]
    field_simp [hsM, hsB2sM]
    ring
  have hFw : (eta_w / sN) * (fstar * rho * Delta * phi_scalar) =
      sB * (sB * (eta_w / ((B : ℝ) * sN))) *
        (fstar * rho * Delta * phi_scalar) := by
    rw [hcoef_w]
  have hFpi : (eta_pi / sM) * (kzero * force_pi sig_pi rho Delta R_act * psi_scalar) =
      sB * (sB * (eta_pi / ((B : ℝ) * sM))) *
        (kzero * force_pi sig_pi rho Delta R_act * psi_scalar) := by
    rw [hcoef_pi]
  have hforce_pi_def : force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2) := by
    unfold force_pi
    rfl
  exact ⟨hdirac, htd, hkw, hkpi, hFw, hFpi, hforce_pi_def⟩

end V0251Cert
