import DMFTFoundations

noncomputable section

namespace V0189Cert

open DMFTFoundations

theorem v0189_ngq_step02_dirac_and_kesten_step
    (N M B : ℕ)
    (sig_pi sig_mu tau : ℝ)
    (rho Delta R_act F i_t gamma c_i c_j u_i u_j v_i v_j : ℝ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * (1 / sig_pi ^ 2) * R_act) ∧
    (let F_next := i_t + gamma * rho * F
     let c_next_i := c_i + u_i + v_i * F
     let c_next_j := c_j + u_j + v_j * F
     (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
     (c_next_i * F_next = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * F ^ 2) ∧
     (c_next_i * c_next_j = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * F ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · unfold force_pi
    rw [div_eq_mul_one_div]
    ring
  · have hK := eq39_kesten_emphatic_trace_step_and_supercritical_l2 i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
    dsimp only at hK
    dsimp only
    exact ⟨hK.1, hK.2.1, hK.2.2.1⟩

end V0189Cert

end
