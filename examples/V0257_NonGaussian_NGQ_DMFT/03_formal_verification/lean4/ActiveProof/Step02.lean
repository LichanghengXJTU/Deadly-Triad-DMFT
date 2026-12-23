import DMFTFoundations
noncomputable section
namespace V0257Cert
open DMFTFoundations

theorem v0257_ngq_step02_dirac_and_kesten_step
    (N M B : ℕ)
    (sig_pi gamma rho Delta R_act i_t F c_i c_j u_i u_j v_i v_j tau : ℝ)
    (G : ℕ → ℕ → ℝ) :
    (dirac_eval N (fun y1 => dirac_eval (y1 + M + B) (fun y2 => G y1 y2)) =
        G N (N + M + B)) ∧
    (force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act * (1 / (sig_pi ^ 2))) ∧
    ((i_t + gamma * rho * F) ^ 2 =
        i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
        (c_i + u_i) * i_t +
          ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
          (v_i * gamma * rho) * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
        (c_i + u_i) * (c_j + u_j) +
          ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
          (v_i * v_j) * F ^ 2) := by
  have hdirac :
      dirac_eval N (fun y1 => dirac_eval (y1 + M + B) (fun y2 => G y1 y2)) =
        G N (N + M + B) :=
    eq06_dirac_embedding_elimination N (fun y1 => y1 + M + B) G
  have hforce :
      force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act * (1 / (sig_pi ^ 2)) := by
    unfold force_pi
    rw [one_div, div_eq_mul_inv]
  have hk :=
    eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  exact ⟨hdirac, hforce, hk.1, hk.2.1, hk.2.2.1⟩

end V0257Cert

end
