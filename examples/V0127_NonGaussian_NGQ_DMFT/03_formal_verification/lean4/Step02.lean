import DMFTFoundations

noncomputable section

namespace V0127Cert

open DMFTFoundations

theorem v0127_ngq_step02_dirac_and_kesten_step
    (N M B : ℕ)
    (sig_pi rho Delta R_act Fcur feta i_next gamma tau : ℝ)
    (c_i c_j u_i u_j v_i v_j : ℝ)
    (p4 : Param4) (step : Param4 → Param4) (G : Param4 → Param4 → ℝ) :
    (dirac_eval p4 (fun y1 => dirac_eval (step y1) (fun y2 => G y1 y2)) = G p4 (step p4)) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2)) ∧
    (Fcur * (rho * Delta) = Fcur * rho * Delta) ∧
    (feta * force_pi sig_pi rho Delta R_act = feta * (rho * Delta * R_act / (sig_pi ^ 2))) ∧
    ((i_next + gamma * rho * Fcur) ^ 2 =
      i_next ^ 2 + 2 * gamma * i_next * rho * Fcur + gamma ^ 2 * rho ^ 2 * Fcur ^ 2) ∧
    ((c_i + u_i + v_i * Fcur) * (i_next + gamma * rho * Fcur) =
      (c_i + u_i) * i_next +
        ((c_i + u_i) * gamma * rho + v_i * i_next) * Fcur +
        (v_i * gamma * rho) * Fcur ^ 2) ∧
    ((c_i + u_i + v_i * Fcur) * (c_j + u_j + v_j * Fcur) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * Fcur +
        (v_i * v_j) * Fcur ^ 2) := by
  have hK := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_next gamma rho Fcur c_i c_j u_i u_j v_i v_j tau
  dsimp only at hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination p4 step G
  · rfl
  · ring
  · have hfp : force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2) := rfl
    exact congrArg (fun z : ℝ => feta * z) hfp
  · exact hK.1
  · exact hK.2.1
  · exact hK.2.2.1

end V0127Cert

end
