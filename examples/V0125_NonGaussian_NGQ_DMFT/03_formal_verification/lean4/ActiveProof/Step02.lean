import DMFTFoundations

noncomputable section
namespace V0125Cert
open DMFTFoundations

theorem v0125_ngq_step02_dirac_and_kesten_step
    (N M B : ℕ)
    (sig_pi sig_mu tau gamma rho Delta R_act f_star Fcur i_t : ℝ)
    (c_i c_j u_i u_j v_i v_j : ℝ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2)) ∧
    (f_star * force_pi sig_pi rho Delta R_act =
      f_star * (rho * Delta * R_act / (sig_pi ^ 2))) ∧
    ((i_t + gamma * rho * Fcur) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * Fcur + gamma ^ 2 * rho ^ 2 * Fcur ^ 2) ∧
    ((c_i + u_i + v_i * Fcur) * (i_t + gamma * rho * Fcur) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * Fcur +
        (v_i * gamma * rho) * Fcur ^ 2) ∧
    ((c_i + u_i + v_i * Fcur) * (c_j + u_j + v_j * Fcur) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * Fcur +
        (v_i * v_j) * Fcur ^ 2) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) :=
    eq06_dirac_embedding_elimination t1 t2 G
  have hforce :
      force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act / (sig_pi ^ 2) := rfl
  have hforce_scaled :
      f_star * force_pi sig_pi rho Delta R_act =
        f_star * (rho * Delta * R_act / (sig_pi ^ 2)) :=
    congrArg (fun x => f_star * x) hforce
  have hk :=
    eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_t gamma rho Fcur c_i c_j u_i u_j v_i v_j tau
  dsimp only at hk
  rcases hk with ⟨hk1, hk2, hk3, _⟩
  exact ⟨hdirac, hforce, hforce_scaled, hk1, hk2, hk3⟩

end V0125Cert
