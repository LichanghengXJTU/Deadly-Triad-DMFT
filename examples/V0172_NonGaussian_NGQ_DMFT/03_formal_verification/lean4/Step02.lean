import DMFTFoundations

noncomputable section

namespace V0172Cert

open DMFTFoundations

theorem v0172_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act Fcur feta : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ)
    (h_sig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    ((feta * (rho * Delta) + Fcur * force_pi sig_pi rho Delta R_act =
      (rho * Delta / sig_pi ^ 2) *
        (feta * sig_pi ^ 2 + Fcur * R_act)) ∧
      (((i_t + gamma * rho * F) ^ 2 =
        i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
        (((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
          (c_i + u_i) * i_t +
            ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
            (v_i * gamma * rho) * F ^ 2) ∧
          ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
            (c_i + u_i) * (c_j + u_j) +
              ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
              (v_i * v_j) * F ^ 2)))) := by
  have hk := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · constructor
    · unfold force_pi
      have hsig2 : sig_pi ^ 2 ≠ 0 := by
        rw [pow_two]
        exact mul_ne_zero h_sig h_sig
      field_simp [hsig2]
      ring
    · constructor
      · exact hk.1
      · constructor
        · exact hk.2.1
        · exact hk.2.2.1

end V0172Cert

end
