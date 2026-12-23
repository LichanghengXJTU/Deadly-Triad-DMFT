import DMFTFoundations

noncomputable section

namespace V0145Cert

open DMFTFoundations

theorem v0145_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi gamma eta_w eta_pi eta_f eta_mu : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu : Vec)
    (s s_next : ℕ)
    (kc rho Delta R_act phi_val psi_val iprime f_etap : ℝ)
    (a : ℕ) (g1 g2 : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℝ)
    (hB : 0 < B) (hN : 0 < N) :
    (dirac_eval a (fun x1 => dirac_eval (g1 x1) (fun x2 =>
        dirac_eval (g2 x2) (fun x3 => G x1 x2 x3)))
      = G a (g1 a) (g2 (g1 a))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * kc * rho * Delta * phi_val =
      (eta_w * kc * rho * Delta * phi_val) / ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi rho Delta R_act * psi_val =
      ((eta_pi * rho * Delta * R_act * psi_val) /
        ((B : ℝ) * Real.sqrt (M : ℝ))) / sig_pi ^ 2) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (iprime + gamma * rho * kc - f_etap) * psi_val =
      (eta_f * (iprime + gamma * rho * kc - f_etap) * psi_val) /
        ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (dot N (fun j => eta_mu * (theta_pi j - theta_mu j)) (phi s) =
      eta_mu * (dot N theta_pi (phi s) - dot N theta_mu (phi s))) ∧
    (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval a (fun x1 => dirac_eval (g1 x1) (fun x2 =>
          dirac_eval (g2 x2) (fun x3 => G x1 x2 x3)))
        = dirac_eval (g2 (g1 a)) (fun x3 => G a (g1 a) x3) := by
          exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ)
            a (fun x1 => g1 x1)
            (fun x1 x2 => dirac_eval (g2 x2) (fun x3 => G x1 x2 x3))
      _ = G a (g1 a) (g2 (g1 a)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · ring
  · unfold force_pi
    ring
  · ring
  · calc
      dot N (fun j => eta_mu * (theta_pi j - theta_mu j)) (phi s)
        = eta_mu * dot N (fun j => theta_pi j - theta_mu j) (phi s) := by
          exact dot_scale_l N eta_mu (fun j => theta_pi j - theta_mu j) (phi s)
      _ = eta_mu * (dot N theta_pi (phi s) - dot N theta_mu (phi s)) := by
          exact congrArg (fun z => eta_mu * z)
            (dot_sub_l N theta_pi theta_mu (phi s))
  · set sB : ℝ := Real.sqrt (B : ℝ)
    set sN : ℝ := Real.sqrt (N : ℝ)
    have hBreal : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsB : sB ≠ 0 := by
      dsimp [sB]
      exact ne_of_gt (Real.sqrt_pos.mpr hBreal)
    have hsN : sN ≠ 0 := by
      dsimp [sN]
      exact ne_of_gt (Real.sqrt_pos.mpr hNreal)
    have hBsq : sB * sB = (B : ℝ) := by
      dsimp [sB]
      exact Real.mul_self_sqrt (le_of_lt hBreal)
    have hprod : sB * sB * sN ≠ 0 :=
      mul_ne_zero (mul_ne_zero hsB hsB) hsN
    have hprod2 : sB * sN ≠ 0 := mul_ne_zero hsB hsN
    rw [← hBsq]
    field_simp [hprod, hprod2, hsB, hsN]
    ring

end V0145Cert
