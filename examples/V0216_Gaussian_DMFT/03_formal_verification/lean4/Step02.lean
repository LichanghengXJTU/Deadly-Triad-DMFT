import DMFTFoundations

noncomputable section

namespace V0216Cert

open DMFTFoundations

theorem v0216_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma tau_act b_mu b_pi : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_mu theta_pi : Vec)
    (s s_next s_theta : ℕ)
    (t1 : ℕ)
    (t2 : ℕ → ℕ)
    (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (eta_w eta_pi sB sN sM Fw Fpi : ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hsB : sB ≠ 0)
    (hsN : sN ≠ 0)
    (hsM : sM ≠ 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    ((tau_act - b_mu + b_pi -
        dot M (fun j => theta_mu j - theta_pi j) (psi s_theta) /
          Real.sqrt (M : ℝ)) =
      tau_act - b_mu + b_pi -
        ((dot M theta_mu (psi s_theta) - dot M theta_pi (psi s_theta)) /
          Real.sqrt (M : ℝ))) ∧
    (force_pi sig_pi rho Delta R_act =
      (1 / sig_pi ^ 2) * (rho * Delta * R_act)) ∧
    ((B : ℝ) * (eta_w / ((B : ℝ) * sN)) * Fw +
        (B : ℝ) * (eta_pi / ((B : ℝ) * sM)) * Fpi =
      (sB * (eta_w / ((B : ℝ) * sN))) * ((B : ℝ) * Fw / sB) +
        (sB * (eta_pi / ((B : ℝ) * sM))) * ((B : ℝ) * Fpi / sB)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let G' : ℕ → ℕ → ℝ := fun y1 y2 =>
      dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)
    calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 => G' y1 y2))
          = G' t1 (t2 t1) :=
            eq06_dirac_embedding_elimination t1 t2 G'
      _ = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := rfl
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [dot_sub_l M theta_mu theta_pi (psi s_theta)]
  · unfold force_pi
    ring
  · field_simp [hB, hsB, hsN, hsM] <;> ring

end V0216Cert
