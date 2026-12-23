import DMFTFoundations

noncomputable section

namespace V0166Cert

open DMFTFoundations

theorem v0166_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ) :
    let F_next := i_t + gamma * rho * F;
    let c_next_i := c_i + u_i + v_i * F;
    let c_next_j := c_j + u_j + v_j * F;
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act =
      (rho * Delta * R_act) * (1 / sig_pi ^ 2)) ∧
    (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (c_next_i * F_next =
      (c_i + u_i) * i_t +
      ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
      (v_i * gamma * rho) * F ^ 2) ∧
    (c_next_i * c_next_j =
      (c_i + u_i) * (c_j + u_j) +
      ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
      (v_i * v_j) * F ^ 2) := by
  change
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act =
      (rho * Delta * R_act) * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (((c_i + u_i + v_i * F) * (i_t + gamma * rho * F)) =
      (c_i + u_i) * i_t +
      ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
      (v_i * gamma * rho) * F ^ 2) ∧
    (((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F)) =
      (c_i + u_i) * (c_j + u_j) +
      ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
      (v_i * v_j) * F ^ 2)
  have hK := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  dsimp only at hK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · calc
      force_pi sig_pi rho Delta R_act
          = rho * Delta * R_act / sig_pi ^ 2 := rfl
      _ = (rho * Delta * R_act) * (sig_pi ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
      _ = (rho * Delta * R_act) * (1 / sig_pi ^ 2) := by
        rw [one_div]
  · exact hK.1
  · exact hK.2.1
  · exact hK.2.2.1

end V0166Cert
