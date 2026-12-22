import DMFTFoundations

noncomputable section

namespace V0003Cert

open DMFTFoundations

theorem v0003_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi sig_mu rho Delta tau xi k_a : ℝ)
    (phi : ℕ → Vec)
    (w w_R : Vec)
    (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → ℝ) :
    dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => H y1 y2 y3))) =
      H t1 (t2 t1) (t3 t1 (t2 t1)) ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) ∧
    dot N (fun j => rho * Delta * phi s j) w = rho * Delta * dot N (phi s) w ∧
    force_pi sig_pi rho Delta (tau + sig_mu * xi) =
      force_pi sig_pi rho Delta tau +
        force_pi sig_pi rho Delta (sig_mu * xi) ∧
    force_pi sig_pi (k_a * rho) Delta (tau + sig_mu * xi) =
      (k_a / (sig_pi ^ 2)) * (rho * Delta * (tau + sig_mu * xi)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eq06_dirac_embedding_elimination
      t1 t2 (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => H y1 y2 y3))]
    unfold dirac_eval
    rfl
  · unfold proj_V
    rw [dot_sub_l N w_R w (phi s)]
    ring
  · exact dot_scale_l N (rho * Delta) (phi s) w
  · unfold force_pi
    ring
  · unfold force_pi
    ring

end V0003Cert

end
