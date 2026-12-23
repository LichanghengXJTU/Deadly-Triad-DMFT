import DMFTFoundations

noncomputable section

namespace V0248Cert

open DMFTFoundations

theorem v0248_ngq_step02_dirac_and_kesten_step
    (t1 : ℝ) (t2 : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (sig_pi rho_act Delta R_act : ℝ)
    (i_t gamma rho_trace F c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
        = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho_act Delta R_act
        = (rho_act * Delta) * (R_act * (1 / sig_pi ^ 2))) ∧
    ((i_t + gamma * rho_trace * F) ^ 2
        = i_t ^ 2 + 2 * gamma * i_t * rho_trace * F
          + gamma ^ 2 * rho_trace ^ 2 * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho_trace * F)
        = (c_i + u_i) * i_t
          + ((c_i + u_i) * gamma * rho_trace + v_i * i_t) * F
          + (v_i * gamma * rho_trace) * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F)
        = (c_i + u_i) * (c_j + u_j)
          + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F
          + (v_i * v_j) * F ^ 2) ∧
    (let g_canon : ℝ := 199 / 200
     let sp_canon : ℝ := 4 / 5
     let h_canon : ℝ := 34 / 25
     let base_l2 : ℝ := g_canon ^ 2 / (sp_canon * Real.sqrt h_canon)
     1 < base_l2 ∧ 1 < base_l2 * Real.exp (tau ^ 2 / h_canon)) := by
  have hK := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho_trace F c_i c_j u_i u_j v_i v_j tau
  dsimp only at hK
  rcases hK with ⟨hKF2, hKcF, hKcc, hKsuper⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · unfold force_pi
    rw [div_eq_mul_inv, one_div]
    ring
  · exact hKF2
  · exact hKcF
  · exact hKcc
  · exact hKsuper

end V0248Cert

end
