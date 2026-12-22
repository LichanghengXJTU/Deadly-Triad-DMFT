import DMFTFoundations

noncomputable section

namespace V0096Cert

open DMFTFoundations

theorem v0096_ngq_step02_dirac_and_kesten_step
    (sig_pi rho Delta R_act f_star F_tr gamma i_t c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval sig_pi
      (fun y1 : ℝ => dirac_eval (rho * y1 + Delta)
        (fun y2 : ℝ => f_star * y1 + R_act * y2 + F_tr))
      = f_star * sig_pi + R_act * (rho * sig_pi + Delta) + F_tr) ∧
    (force_pi sig_pi rho Delta R_act
      = (rho * Delta * R_act) * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F_tr) ^ 2
      = i_t ^ 2 + 2 * gamma * i_t * rho * F_tr + gamma ^ 2 * rho ^ 2 * F_tr ^ 2) ∧
    ((c_i + u_i + v_i * F_tr) * (i_t + gamma * rho * F_tr)
      = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F_tr + (v_i * gamma * rho) * F_tr ^ 2) ∧
    ((c_i + u_i + v_i * F_tr) * (c_j + u_j + v_j * F_tr)
      = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F_tr + (v_i * v_j) * F_tr ^ 2) := by
  have hdirac :
      dirac_eval sig_pi
        (fun y1 : ℝ => dirac_eval (rho * y1 + Delta)
          (fun y2 : ℝ => f_star * y1 + R_act * y2 + F_tr))
        = f_star * sig_pi + R_act * (rho * sig_pi + Delta) + F_tr :=
    eq06_dirac_embedding_elimination sig_pi (fun y1 : ℝ => rho * y1 + Delta)
      (fun y1 y2 : ℝ => f_star * y1 + R_act * y2 + F_tr)
  have hforce :
      force_pi sig_pi rho Delta R_act
        = (rho * Delta * R_act) * (1 / sig_pi ^ 2) := by
    unfold force_pi
    rw [one_div, div_eq_mul_inv]
  have hk :
      (i_t + gamma * rho * F_tr) ^ 2
        = i_t ^ 2 + 2 * gamma * i_t * rho * F_tr + gamma ^ 2 * rho ^ 2 * F_tr ^ 2 := by
    have hkfull :=
      eq39_kesten_emphatic_trace_step_and_supercritical_l2
        i_t gamma rho F_tr c_i c_j u_i u_j v_i v_j tau
    dsimp only at hkfull
    exact hkfull.1
  have hk2 :
      (c_i + u_i + v_i * F_tr) * (i_t + gamma * rho * F_tr)
        = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F_tr + (v_i * gamma * rho) * F_tr ^ 2 := by
    have hkfull :=
      eq39_kesten_emphatic_trace_step_and_supercritical_l2
        i_t gamma rho F_tr c_i c_j u_i u_j v_i v_j tau
    dsimp only at hkfull
    exact hkfull.2.1
  have hk3 :
      (c_i + u_i + v_i * F_tr) * (c_j + u_j + v_j * F_tr)
        = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F_tr + (v_i * v_j) * F_tr ^ 2 := by
    have hkfull :=
      eq39_kesten_emphatic_trace_step_and_supercritical_l2
        i_t gamma rho F_tr c_i c_j u_i u_j v_i v_j tau
    dsimp only at hkfull
    exact hkfull.2.2.1
  exact ⟨hdirac, hforce, hk, hk2, hk3⟩

end V0096Cert
