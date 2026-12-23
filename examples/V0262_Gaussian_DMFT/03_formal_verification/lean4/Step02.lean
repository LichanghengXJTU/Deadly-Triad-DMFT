import DMFTFoundations

noncomputable section

namespace V0262Cert

open DMFTFoundations

def Step02_m (M : ℕ) (b : ℝ) (theta psi : Vec) : ℝ :=
  b + (Real.sqrt (M : ℝ))⁻¹ * dot M theta psi

theorem v0262_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (hN : 0 < N) (hB : 0 < B)
    (gamma eta_w eta_pi eta_f eta_mu : ℝ)
    (sig_pi rho_val delta_val R_act k_c k_a : ℝ)
    (i_val f_eta f_next : ℝ)
    (b_pi b_mu : ℝ)
    (phi : ℕ → Vec) (w w_R theta_pi theta_mu psi_s psi_s' : Vec)
    (s s_next : ℕ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (Step02_m M b_mu theta_mu psi_s - Step02_m M b_pi theta_pi psi_s =
      (b_mu - b_pi) +
        (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun j => theta_mu j - theta_pi j) psi_s) ∧
    (dot N (fun j =>
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * k_c * rho_val * delta_val *
          phi s j) (phi s) =
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * k_c * rho_val * delta_val *
        dot N (phi s) (phi s)) ∧
    (dot M (fun j =>
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * k_a *
          force_pi sig_pi rho_val delta_val R_act * psi_s j) psi_s =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * k_a *
        (rho_val * delta_val * R_act / sig_pi ^ 2) *
          dot M psi_s psi_s) ∧
    (dot M (fun j =>
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (i_val + gamma * rho_val * f_eta - f_next) * psi_s' j) psi_s' =
      (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_val + gamma * rho_val * f_eta - f_next) *
          dot M psi_s' psi_s') ∧
    (dot M (fun j => eta_mu * (theta_pi j - theta_mu j)) psi_s =
      eta_mu * (dot M theta_pi psi_s - dot M theta_mu psi_s)) ∧
    ((Real.sqrt (B : ℝ) *
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ^ 2 *
          (B : ℝ) * (N : ℝ) = eta_w ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
            rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold Step02_m
    rw [dot_sub_l] <;> ring
  · rw [dot_scale_l] <;> ring
  · rw [dot_scale_l]
    unfold force_pi <;> ring
  · rw [dot_scale_l] <;> ring
  · rw [dot_scale_l, dot_sub_l] <;> ring
  · have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNposR
    have hBnonneg : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hBposR
    have hNsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNnonneg
    have hBsq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt hBnonneg
    set sB : ℝ := Real.sqrt (B : ℝ)
    set sN : ℝ := Real.sqrt (N : ℝ)
    have hBsq' : sB ^ 2 = (B : ℝ) := by simpa [sB] using hBsq
    have hNsq' : sN ^ 2 = (N : ℝ) := by simpa [sN] using hNsq
    have hsB_ne : sB ≠ 0 := by
      intro hs
      have hBzero : (B : ℝ) = 0 := by
        rw [← hBsq', hs]
        norm_num
      linarith
    have hsN_ne : sN ≠ 0 := by
      intro hs
      have hNzero : (N : ℝ) = 0 := by
        rw [← hNsq', hs]
        norm_num
      linarith
    have hsB2_ne : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB_ne
    have hsN2_ne : sN ^ 2 ≠ 0 := pow_ne_zero 2 hsN_ne
    have hden_ne : sB ^ 2 * sN ≠ 0 := mul_ne_zero hsB2_ne hsN_ne
    change (sB * (eta_w / ((B : ℝ) * sN))) ^ 2 *
        (B : ℝ) * (N : ℝ) = eta_w ^ 2
    rw [← hBsq', ← hNsq']
    field_simp [hsB_ne, hsN_ne, hsB2_ne, hsN2_ne, hden_ne] <;> ring

end V0262Cert
