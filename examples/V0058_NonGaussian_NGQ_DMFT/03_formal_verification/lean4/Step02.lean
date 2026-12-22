import DMFTFoundations

noncomputable section

namespace V0058Cert

open DMFTFoundations

theorem v0058_ngq_step02_dirac_and_kesten_step
    (w_next theta_pi_next theta_mu_next tau : ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j : ℝ) :
    (dirac_eval w_next
        (fun w => dirac_eval theta_pi_next
          (fun th => dirac_eval theta_mu_next
            (fun mu => w + th + mu + tau)))
      = w_next + theta_pi_next + theta_mu_next + tau) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F ^ 2) := by
  have hdirac1 :
      dirac_eval w_next
          (fun w => dirac_eval theta_pi_next
            (fun th => dirac_eval theta_mu_next
              (fun mu => w + th + mu + tau)))
        = dirac_eval theta_mu_next
            (fun mu => w_next + theta_pi_next + mu + tau) := by
    simpa using
      (eq06_dirac_embedding_elimination (Y1 := ℝ) (Y2 := ℝ)
        w_next (fun _ : ℝ => theta_pi_next)
        (fun w th => dirac_eval theta_mu_next
          (fun mu => w + th + mu + tau)))
  have hdirac2 :
      dirac_eval theta_mu_next
          (fun mu => w_next + theta_pi_next + mu + tau)
        = w_next + theta_pi_next + theta_mu_next + tau := by
    rfl
  have hdirac :
      dirac_eval w_next
          (fun w => dirac_eval theta_pi_next
            (fun th => dirac_eval theta_mu_next
              (fun mu => w + th + mu + tau)))
        = w_next + theta_pi_next + theta_mu_next + tau := by
    exact hdirac1.trans hdirac2
  have hforce :
      force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act * (1 / sig_pi ^ 2) := by
    unfold force_pi
    calc
      rho * Delta * R_act / sig_pi ^ 2
          = rho * Delta * R_act * (sig_pi ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
      _ = rho * Delta * R_act * (1 / sig_pi ^ 2) := by
            rw [one_div]
  have hk := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  dsimp only at hk
  exact ⟨hdirac, hforce, hk.1, hk.2.1, hk.2.2.1⟩

end V0058Cert
