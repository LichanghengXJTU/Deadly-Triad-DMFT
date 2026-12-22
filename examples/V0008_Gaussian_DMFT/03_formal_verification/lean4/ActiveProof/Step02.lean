import DMFTFoundations

noncomputable section

namespace V0008Cert

open DMFTFoundations

theorem v0008_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi gamma k_c k_a rho Delta R_act chi i_next k_a_next : ℝ)
    (eta_w eta_pi eta_f sB sN sM : ℝ)
    (hsB : sB ≠ 0)
    (hB : (B : ℝ) = sB * sB)
    (hsN : sN ≠ 0)
    (hsM : sM ≠ 0)
    (phi : ℕ → Vec)
    (psi : Vec)
    (w w_R theta_pi : Vec)
    (s s_next : ℕ)
    (Y1 Y2 Y3 : Type)
    (t1 : Y1)
    (t2 : Y1 → Y2)
    (t3 : Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 (t2 t1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ (sB * (eta_w / ((B : ℝ) * sN))
        + (eta_w / ((B : ℝ) * sN)) * k_c * rho * Delta * proj_V N phi w_R s
        + (eta_pi / ((B : ℝ) * sM)) * k_a * rho * Delta * R_act * dot M theta_pi psi
        + (eta_f / ((B : ℝ) * sM)) * chi * dot M psi psi =
      eta_w / (sB * sN)
        + (eta_w * k_c * rho * Delta * proj_V N phi w_R s) / ((B : ℝ) * sN)
        + (eta_pi * k_a * rho * Delta * R_act * dot M theta_pi psi) / ((B : ℝ) * sM)
        + (eta_f * chi * dot M psi psi) / ((B : ℝ) * sM))
    ∧ (force_pi sig_pi rho Delta R_act * dot M theta_pi psi =
      (rho * Delta * (R_act / (sig_pi ^ 2))) * dot M theta_pi psi)
    ∧ (chi - (i_next + gamma * rho * k_a - k_a_next) =
      (chi + k_a_next) - (i_next + gamma * rho * k_a)) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 (t2 t1)) := by
    rw [eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))]
    rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hforce :
      sB * (eta_w / ((B : ℝ) * sN))
        + (eta_w / ((B : ℝ) * sN)) * k_c * rho * Delta * proj_V N phi w_R s
        + (eta_pi / ((B : ℝ) * sM)) * k_a * rho * Delta * R_act * dot M theta_pi psi
        + (eta_f / ((B : ℝ) * sM)) * chi * dot M psi psi =
      eta_w / (sB * sN)
        + (eta_w * k_c * rho * Delta * proj_V N phi w_R s) / ((B : ℝ) * sN)
        + (eta_pi * k_a * rho * Delta * R_act * dot M theta_pi psi) / ((B : ℝ) * sM)
        + (eta_f * chi * dot M psi psi) / ((B : ℝ) * sM) := by
    rw [hB]
    have hsBB : sB * sB ≠ 0 := mul_ne_zero hsB hsB
    have hsBN : sB * sN ≠ 0 := mul_ne_zero hsB hsN
    have hsBBN : (sB * sB) * sN ≠ 0 := mul_ne_zero hsBB hsN
    have hsBBM : (sB * sB) * sM ≠ 0 := mul_ne_zero hsBB hsM
    field_simp [hsB, hsBB, hsN, hsM, hsBN, hsBBN, hsBBM]
    ring
  have hforcepi :
      force_pi sig_pi rho Delta R_act * dot M theta_pi psi =
      (rho * Delta * (R_act / (sig_pi ^ 2))) * dot M theta_pi psi := by
    unfold force_pi
    ring
  have hlearn :
      chi - (i_next + gamma * rho * k_a - k_a_next) =
      (chi + k_a_next) - (i_next + gamma * rho * k_a) := by
    ring
  exact ⟨hdirac, htd, hforce, hforcepi, hlearn⟩

end V0008Cert
