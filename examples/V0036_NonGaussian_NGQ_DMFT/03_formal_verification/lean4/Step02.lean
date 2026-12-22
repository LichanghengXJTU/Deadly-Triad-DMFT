import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

theorem v0036_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (Gfun : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma rho_k F c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => Gfun y1 y2)) = Gfun t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho_k * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho_k * F + gamma ^ 2 * rho_k ^ 2 * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho_k * F) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho_k + v_i * i_t) * F +
        (v_i * gamma * rho_k) * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F ^ 2) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 Gfun
  · constructor
    · unfold force_pi
      ring
    · constructor
      · exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2 i_t gamma rho_k F c_i c_j u_i u_j v_i v_j tau).1
      · constructor
        · exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2 i_t gamma rho_k F c_i c_j u_i u_j v_i v_j tau).2.1
        · exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2 i_t gamma rho_k F c_i c_j u_i u_j v_i v_j tau).2.2.1

end V0036Cert
