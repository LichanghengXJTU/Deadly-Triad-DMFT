import DMFTFoundations

noncomputable section

namespace V0177Cert

open DMFTFoundations

theorem v0177_ngq_step02_dirac_and_kesten_step
    (sig_pi rho Delta R_act i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ)
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) ∧
    force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2) ∧
    (i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2 ∧
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F ^ 2) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) :=
    eq06_dirac_embedding_elimination t1 t2 G
  have hforce :
      force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act / (sig_pi ^ 2) :=
    rfl
  have h39 :
      let F_next := i_t + gamma * rho * F
      let c_next_i := c_i + u_i + v_i * F
      let c_next_j := c_j + u_j + v_j * F
      (F_next ^ 2 =
          i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
      (c_next_i * F_next =
          (c_i + u_i) * i_t +
            ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
            (v_i * gamma * rho) * F ^ 2) ∧
      (c_next_i * c_next_j =
          (c_i + u_i) * (c_j + u_j) +
            ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
            (v_i * v_j) * F ^ 2) ∧
      (let g_canon : ℝ := 199 / 200
       let sp_canon : ℝ := 4 / 5
       let h_canon : ℝ := 34 / 25
       let base_l2 : ℝ := g_canon ^ 2 / (sp_canon * Real.sqrt h_canon)
       1 < base_l2 ∧ 1 < base_l2 * Real.exp (tau ^ 2 / h_canon)) :=
    eq39_kesten_emphatic_trace_step_and_supercritical_l2
      i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  dsimp only at h39
  refine ⟨hdirac, hforce, h39.1, h39.2.1, h39.2.2.1⟩

end V0177Cert
