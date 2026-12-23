import DMFTFoundations

noncomputable section

namespace V0162Cert

open DMFTFoundations

theorem v0162_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type*} (target : Y1) (step : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval target (fun y1 => dirac_eval (step y1) (fun y2 => G y1 y2)) =
        G target (step target)) ∧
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
  have hd :
      dirac_eval target (fun y1 => dirac_eval (step y1) (fun y2 => G y1 y2)) =
        G target (step target) :=
    eq06_dirac_embedding_elimination target step G
  have hf :
      force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act * (1 / sig_pi ^ 2) := by
    unfold force_pi
    calc
      rho * Delta * R_act / sig_pi ^ 2
          = (rho * Delta * R_act) * (sig_pi ^ 2)⁻¹ := by
              rw [div_eq_mul_inv]
      _ = (rho * Delta * R_act) * (1 / sig_pi ^ 2) := by
              rw [one_div]
  have hk :=
    eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  exact ⟨hd, hf, hk.1, hk.2.1, hk.2.2.1⟩

end V0162Cert
