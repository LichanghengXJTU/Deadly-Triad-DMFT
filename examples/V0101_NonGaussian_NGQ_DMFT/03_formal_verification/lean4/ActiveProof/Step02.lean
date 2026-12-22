import DMFTFoundations

noncomputable section

namespace V0101Cert

open DMFTFoundations

theorem v0101_ngq_step02_dirac_and_kesten_step
    (Y1 Y2 : Type*) (t1 : Y1) (t2 : Y1 → Y2)
    (G : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F_t c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act = (rho * Delta * R_act) * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F_t) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F_t + gamma ^ 2 * rho ^ 2 * F_t ^ 2) ∧
    (((c_i + u_i + v_i * F_t) * (i_t + gamma * rho * F_t)) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F_t +
        (v_i * gamma * rho) * F_t ^ 2) ∧
    (((c_i + u_i + v_i * F_t) * (c_j + u_j + v_j * F_t)) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F_t +
        (v_i * v_j) * F_t ^ 2) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) := by
    exact eq06_dirac_embedding_elimination t1 t2 G
  have hforce :
      force_pi sig_pi rho Delta R_act =
        (rho * Delta * R_act) * (1 / sig_pi ^ 2) := by
    unfold force_pi
    simp only [div_eq_mul_inv, one_mul]
  have hk :=
    eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_t gamma rho F_t c_i c_j u_i u_j v_i v_j tau
  dsimp only at hk
  exact And.intro hdirac
    (And.intro hforce
      (And.intro hk.1
        (And.intro hk.2.1 hk.2.2.1)))

end V0101Cert
