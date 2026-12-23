import DMFTFoundations

noncomputable section

open DMFTFoundations

namespace V0256Cert

theorem v0256_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type*} (s : Y1) (next : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act kz : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ) :
    (dirac_eval s (fun y1 => dirac_eval (next y1) (fun y2 => G y1 y2))
        = G s (next s)) ∧
    (kz * force_pi sig_pi rho Delta R_act
        = kz * rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F) ^ 2
        = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F)
        = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F)
        = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * F ^ 2) := by
  have hdirac : dirac_eval s (fun y1 => dirac_eval (next y1) (fun y2 => G y1 y2)) = G s (next s) :=
    eq06_dirac_embedding_elimination s next G
  have hforce : kz * force_pi sig_pi rho Delta R_act = kz * rho * Delta * R_act * (1 / sig_pi ^ 2) := by
    unfold force_pi
    simp only [div_eq_mul_inv]
    ring
  have h39 := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamma rho F c_i c_j u_i u_j v_i v_j tau
  dsimp only at h39
  rcases h39 with ⟨hF, hcF, hcc, _⟩
  exact ⟨hdirac, hforce, hF, hcF, hcc⟩

end V0256Cert
