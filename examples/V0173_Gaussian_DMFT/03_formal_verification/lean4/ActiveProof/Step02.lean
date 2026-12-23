import DMFTFoundations

noncomputable section

namespace V0173Cert

open DMFTFoundations

theorem v0173_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_w eta_f sig_pi sig_mu : ℝ)
    (phi : ℕ → Vec)
    (psi_next : Vec)
    (w w_R : Vec)
    (s s_next : ℕ)
    (state0 : ℕ)
    (tau_field : ℕ → ℝ)
    (R_field : ℕ → ℝ → ℝ)
    (G : ℕ → ℝ → ℝ → ℝ)
    (f rho Delta R_act interest feta feta_next F_w : ℝ)
    (hN : 0 < N) (hB : 0 < B) :
    (dirac_eval state0
      (fun st => dirac_eval (tau_field st)
        (fun tau => dirac_eval (R_field st tau)
          (fun R => G st tau R)))
      = G state0 (tau_field state0) (R_field state0 (tau_field state0))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (f * force_pi sig_pi rho Delta R_act =
      f * (rho * Delta) * R_act / (sig_pi ^ 2)) ∧
    (dot N
        (fun j => (interest + gamma * rho * feta - feta_next) * psi_next j)
        (fun j => psi_next j)
      = dot N
        (fun j => interest * psi_next j +
          gamma * rho * feta * psi_next j - feta_next * psi_next j)
        (fun j => psi_next j)) ∧
    ((B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * F_w =
      eta_w * F_w / Real.sqrt (N : ℝ)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hNpos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval state0
          (fun st => dirac_eval (tau_field st)
            (fun tau => dirac_eval (R_field st tau)
              (fun R => G st tau R)))
          = dirac_eval (tau_field state0)
              (fun tau => dirac_eval (R_field state0 tau)
                (fun R => G state0 tau R)) := by
            exact eq06_dirac_embedding_elimination state0 tau_field
              (fun st tau => dirac_eval (R_field st tau)
                (fun R => G st tau R))
      _ = G state0 (tau_field state0) (R_field state0 (tau_field state0)) := by
            exact eq06_dirac_embedding_elimination (tau_field state0)
              (fun tau => R_field state0 tau)
              (fun tau R => G state0 tau R)
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    ring
  · unfold dot
    apply sumN_ext
    intro j hj
    ring
  · field_simp [hBne, hsqrtN]
    ring

end V0173Cert
