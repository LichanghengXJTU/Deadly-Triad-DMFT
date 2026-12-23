import DMFTFoundations

noncomputable section

namespace V0187Cert

open DMFTFoundations

theorem v0187_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho_d Delta_d R_act : ℝ)
    (i_t gamma rho_k F c_i c_j u_i u_j v_i v_j : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho_d Delta_d R_act =
      rho_d * Delta_d * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho_k * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho_k * F +
        gamma ^ 2 * rho_k ^ 2 * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho_k * F) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho_k + v_i * i_t) * F +
        (v_i * gamma * rho_k) * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F ^ 2) := by
  have hD :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) :=
    eq06_dirac_embedding_elimination t1 t2 G
  have hF :
      force_pi sig_pi rho_d Delta_d R_act =
        rho_d * Delta_d * R_act * (1 / sig_pi ^ 2) := by
    calc
      force_pi sig_pi rho_d Delta_d R_act
          = (rho_d * Delta_d * R_act) / (sig_pi ^ 2) := rfl
      _ = (rho_d * Delta_d * R_act) * ((sig_pi ^ 2)⁻¹) :=
        div_eq_mul_inv (rho_d * Delta_d * R_act) (sig_pi ^ 2)
      _ = (rho_d * Delta_d * R_act) * (1 / sig_pi ^ 2) :=
        congrArg (fun z => (rho_d * Delta_d * R_act) * z)
          (one_div (sig_pi ^ 2)).symm
  have hK := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho_k F c_i c_j u_i u_j v_i v_j 0
  have hK1 :
      (i_t + gamma * rho_k * F) ^ 2 =
        i_t ^ 2 + 2 * gamma * i_t * rho_k * F +
          gamma ^ 2 * rho_k ^ 2 * F ^ 2 := by
    simpa using hK.1
  have hK2 :
      (c_i + u_i + v_i * F) * (i_t + gamma * rho_k * F) =
        (c_i + u_i) * i_t +
          ((c_i + u_i) * gamma * rho_k + v_i * i_t) * F +
          (v_i * gamma * rho_k) * F ^ 2 := by
    simpa using hK.2.1
  have hK3 :
      (c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
        (c_i + u_i) * (c_j + u_j) +
          ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
          (v_i * v_j) * F ^ 2 := by
    simpa using hK.2.2.1
  exact And.intro hD (And.intro hF (And.intro hK1 (And.intro hK2 hK3)))

end V0187Cert
