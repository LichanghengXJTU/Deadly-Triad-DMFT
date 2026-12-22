import DMFTFoundations

noncomputable section

namespace V0123Cert

open DMFTFoundations

theorem v0123_ngq_step02_dirac_and_kesten_step
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rhoImp Delta R_act : ℝ)
    (i_t gamK rhoK F c_i c_j u_i u_j v_i v_j tau : ℝ) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1) ∧
    force_pi sig_pi rhoImp Delta R_act =
      rhoImp * Delta * R_act * (1 / sig_pi ^ 2) ∧
    (i_t + gamK * rhoK * F) ^ 2 =
      i_t ^ 2 + 2 * gamK * i_t * rhoK * F + gamK ^ 2 * rhoK ^ 2 * F ^ 2 ∧
    (c_i + u_i + v_i * F) * (i_t + gamK * rhoK * F) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamK * rhoK + v_i * i_t) * F +
        (v_i * gamK * rhoK) * F ^ 2 ∧
    (c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F ^ 2 := by
  have hD : dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1) := eq06_dirac_embedding_elimination t1 t2 G
  have hF : force_pi sig_pi rhoImp Delta R_act =
      rhoImp * Delta * R_act * (1 / sig_pi ^ 2) := by
    unfold force_pi
    simp only [div_eq_mul_inv, one_div, one_mul]
  have hK := eq39_kesten_emphatic_trace_step_and_supercritical_l2
    i_t gamK rhoK F c_i c_j u_i u_j v_i v_j tau
  dsimp only at hK
  exact ⟨hD, ⟨hF, ⟨hK.1, ⟨hK.2.1, hK.2.2.1⟩⟩⟩⟩

end V0123Cert
