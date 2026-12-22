import DMFTFoundations

noncomputable section

namespace V0065Cert

open DMFTFoundations

theorem v0065_ngq_step02_dirac_and_kesten_step
    (t1 : ℝ) (t2 : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (((c_i + u_i + v_i * F) * (i_t + gamma * rho * F)) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * F ^ 2) ∧
    (((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F)) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F ^ 2) := by
  have h39 := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  dsimp only at h39
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · unfold force_pi
    rw [one_div, div_eq_mul_inv]
  · exact h39.1
  · exact h39.2.1
  · exact h39.2.2.1

end V0065Cert
