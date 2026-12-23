import DMFTFoundations
noncomputable section
namespace V0144Cert
open DMFTFoundations

theorem v0144_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℝ)
    (gamma eta_w eta_pi eta_f : ℝ)
    (sig_pi sig_mu rho Delta : ℝ) (sig_pi_ne : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ)
    (f_eta f_eta_next eta_dot i_s tau xi R_act eta_obs : ℝ)
    (hf_eta : f_eta = 1 + eta_dot / Real.sqrt (M : ℝ))
    (hR_act : R_act = tau + sig_mu * xi) :
    (dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s) +
              gamma * dot N w (phi s_next))) ∧
      ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (dot N w_R (phi s) - dot N w (phi s) +
            gamma * dot N w (phi s_next))
        = eta_w *
            (dot N (fun j => w_R j - w j) (phi s) +
              gamma * dot N w (phi s_next)) /
            ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
      ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (f_eta * force_pi sig_pi rho Delta R_act)
        = eta_pi * f_eta * rho * Delta * R_act /
            ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
      (f_eta * force_pi sig_pi rho Delta R_act
        = force_pi sig_pi rho Delta R_act +
            (eta_dot / Real.sqrt (M : ℝ)) *
              force_pi sig_pi rho Delta R_act) ∧
      (force_pi sig_pi rho Delta R_act
        = force_pi sig_pi rho Delta tau +
            force_pi sig_pi rho Delta (sig_mu * xi)) ∧
      ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((i_s + gamma * rho * f_eta - f_eta_next) * eta_obs)
        = eta_f * (i_s + gamma * rho * f_eta - f_eta_next) * eta_obs /
            ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  have hBposR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNposR)
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMposR)
  have hsig2ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 sig_pi_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))]
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [dot_sub_l N w_R w (phi s)]
    field_simp [hBne, hsqrtNne] <;> ring
  · unfold force_pi
    field_simp [hBne, hsqrtMne, hsig2ne, sig_pi_ne] <;> ring
  · rw [hf_eta]
    ring
  · rw [hR_act]
    unfold force_pi
    rw [mul_add, add_div]
  · field_simp [hBne, hsqrtMne] <;> ring

end V0144Cert
