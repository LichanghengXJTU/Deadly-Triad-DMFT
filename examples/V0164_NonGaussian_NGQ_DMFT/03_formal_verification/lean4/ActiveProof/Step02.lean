import DMFTFoundations

noncomputable section

namespace V0164Cert

open DMFTFoundations

theorem v0164_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho delta Ract i_t gamma fcur c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval t1
        (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1)) ∧
    (force_pi sig_pi rho delta Ract =
        rho * delta * Ract * (1 / (sig_pi ^ 2))) ∧
    (let F_next := i_t + gamma * rho * fcur
     let c_next_i := c_i + u_i + v_i * fcur
     let c_next_j := c_j + u_j + v_j * fcur
     (F_next ^ 2 =
        i_t ^ 2 + 2 * gamma * i_t * rho * fcur +
          gamma ^ 2 * rho ^ 2 * fcur ^ 2) ∧
     (c_next_i * F_next =
        (c_i + u_i) * i_t +
          ((c_i + u_i) * gamma * rho + v_i * i_t) * fcur +
          (v_i * gamma * rho) * fcur ^ 2) ∧
     (c_next_i * c_next_j =
        (c_i + u_i) * (c_j + u_j) +
          ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * fcur +
          (v_i * v_j) * fcur ^ 2)) := by
  have hDirac : dirac_eval t1
      (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1) := by
    exact eq06_dirac_embedding_elimination t1 t2 G
  have hForce : force_pi sig_pi rho delta Ract =
      rho * delta * Ract * (1 / (sig_pi ^ 2)) := by
    unfold force_pi
    rw [one_div]
    exact div_eq_mul_inv (rho * delta * Ract) (sig_pi ^ 2)
  have hK := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho fcur c_i c_j u_i u_j v_i v_j tau
  dsimp only at hK
  refine ⟨hDirac, hForce, ?_⟩
  dsimp only
  exact ⟨hK.1, hK.2.1, hK.2.2.1⟩

end V0164Cert
