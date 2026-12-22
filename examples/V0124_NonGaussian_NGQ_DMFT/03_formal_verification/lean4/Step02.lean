import DMFTFoundations

noncomputable section

namespace V0124Cert

open DMFTFoundations

theorem v0124_ngq_step02_dirac_and_kesten_step
    (N M B : ℕ)
    (s0 : ℕ) (snext : ℕ → ℕ) (kernel : ℕ → ℕ → ℝ)
    (sig_pi rho Delta R_act kzero Fcur i_t gamma c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval s0 (fun s => dirac_eval (snext s) (fun s' => kernel s s'))
        = kernel s0 (snext s0)) ∧
    (Fcur * (rho * Delta) + kzero * force_pi sig_pi rho Delta R_act
        = Fcur * (rho * Delta)
          + kzero * rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * Fcur) ^ 2
        = i_t ^ 2 + 2 * gamma * i_t * rho * Fcur
          + gamma ^ 2 * rho ^ 2 * Fcur ^ 2) ∧
    (((c_i + u_i) + v_i * Fcur) * (i_t + gamma * rho * Fcur)
        = (c_i + u_i) * i_t
          + ((c_i + u_i) * gamma * rho + v_i * i_t) * Fcur
          + (v_i * gamma * rho) * Fcur ^ 2) ∧
    (((c_i + u_i) + v_i * Fcur) * ((c_j + u_j) + v_j * Fcur)
        = (c_i + u_i) * (c_j + u_j)
          + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * Fcur
          + (v_i * v_j) * Fcur ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination s0 snext kernel
  · have hdiv : rho * Delta * R_act / sig_pi ^ 2
        = (rho * Delta * R_act) * (sig_pi ^ 2)⁻¹ := div_eq_mul_inv _ _
    have hone : (1 / sig_pi ^ 2 : ℝ) = (sig_pi ^ 2)⁻¹ := one_div _
    rw [force_pi, hdiv, hone]
    ring
  · exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_t gamma rho Fcur c_i c_j u_i u_j v_i v_j tau).1
  · exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_t gamma rho Fcur c_i c_j u_i u_j v_i v_j tau).2.1
  · exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_t gamma rho Fcur c_i c_j u_i u_j v_i v_j tau).2.2.1

end V0124Cert
