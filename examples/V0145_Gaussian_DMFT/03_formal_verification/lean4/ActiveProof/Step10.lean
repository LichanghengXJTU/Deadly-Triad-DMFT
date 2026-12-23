import DMFTFoundations

noncomputable section

namespace V0145Cert

open DMFTFoundations

theorem v0145_step10_closed_macro_evolution_and_symmetry
    (D Bbatch S_cnt : ℕ)
    (P A Q1 P_dyn A_dyn Sigma_step : Mat)
    (bbar c_start : Vec)
    (p0 p1 : Vec)
    (mu0 mu1 : ℕ → Vec)
    (W0 W1 : ℕ → Mat)
    (h_step : ℕ → Vec)
    (i k j : ℕ)
    (hB : 0 < Bbatch)
    (hi : i < D) (hk : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymP_dyn : ∀ r s, r < D → s < D → P_dyn r s = P_dyn s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    ( (P i k + mat_mul D P (mat_trans A) i k +
          mat_trans (mat_mul D P (mat_trans A)) i k +
          (1 / (Bbatch : ℝ)) * (Q1 i k - mat_outer bbar bbar i k) +
          (((Bbatch : ℝ) - 1) / (Bbatch : ℝ)) *
            mat_mul D (mat_mul D A P) (mat_trans A) i k =
        mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k +
          (1 / (Bbatch : ℝ)) *
            (Q1 i k - mat_outer bbar bbar i k -
              mat_mul D (mat_mul D A P) (mat_trans A) i k)) ∧
      (Bbatch = 1 →
        mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k +
          (1 / (Bbatch : ℝ)) *
            (Q1 i k - mat_outer bbar bbar i k -
              mat_mul D (mat_mul D A P) (mat_trans A) i k) =
        P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k -
          mat_outer bbar bbar i k) ) ∧
    ( mat_trans
        (mat_add (mat_mul D (mat_mul D A_dyn P_dyn) (mat_trans A_dyn)) Sigma_step) i k =
      mat_add (mat_mul D (mat_mul D A_dyn P_dyn) (mat_trans A_dyn)) Sigma_step i k ) ∧
    ( let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
      sumN S_cnt (fun s =>
          p0 s * (W0 s i k + mu0 s i * mu0 s k) +
            p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
          cbar i * cbar k =
        sumN S_cnt (fun s =>
          p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
            p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))) ) ∧
    ( let C_B := acc_prefix Bbatch h_step;
      (c_start i + C_B i) * (c_start j + C_B j) =
        c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
          sumN Bbatch (fun t =>
            acc_prefix t h_step i * h_step t j +
              h_step t i * acc_prefix t h_step j +
              h_step t i * h_step t j) ) := by
  have h30 := eq30_macroscopic_noise_covariance_evolution_equivalence D Bbatch P A Q1 bbar i k hB hi hk hsymP
  have h45 := eq45_closed_canonical_covariance_lyapunov_symmetry D P_dyn A_dyn Sigma_step i k hi hk hsymP_dyn hsymS
  have h34 := eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass
  have h37 := eq37_markov_intra_batch_forward_backward_bridge_identity Bbatch c_start h_step i j
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h30
  · exact h45
  · exact h34
  · exact h37

end V0145Cert
