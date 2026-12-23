import DMFTFoundations

noncomputable section

namespace V0234Cert

open DMFTFoundations

theorem v0234_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ)
    (hsig : sig_pi ≠ 0) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) ∧
    (sig_pi ^ 2 * force_pi sig_pi rho Delta R_act = rho * Delta * R_act) ∧
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (((c_i + u_i) + v_i * F) * (i_t + gamma * rho * F) =
      (c_i + u_i) * i_t +
        (((c_i + u_i) * gamma * rho) + v_i * i_t) * F +
          (v_i * gamma * rho) * F ^ 2) ∧
    (((c_i + u_i) + v_i * F) * ((c_j + u_j) + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
        (((c_i + u_i) * v_j) + v_i * (c_j + u_j)) * F +
          (v_i * v_j) * F ^ 2) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1) := by
    exact eq06_dirac_embedding_elimination t1 t2 G
  have hforce :
      sig_pi ^ 2 * force_pi sig_pi rho Delta R_act = rho * Delta * R_act := by
    have hsq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    unfold force_pi
    field_simp [hsq] <;> ring
  have hk := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  refine ⟨hdirac, ?_⟩
  refine ⟨hforce, ?_⟩
  refine ⟨hk.1, ?_⟩
  refine ⟨hk.2.1, ?_⟩
  exact hk.2.2.1

end V0234Cert
