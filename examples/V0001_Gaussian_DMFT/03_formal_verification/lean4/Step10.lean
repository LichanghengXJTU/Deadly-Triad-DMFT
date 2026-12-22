import DMFTFoundations
noncomputable section
namespace V0001Cert
open DMFTFoundations

theorem v0001_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt : ℕ)
    (P A Q1 A_dyn Sigma_step : Mat)
    (bbar c_start : Vec)
    (h_step : ℕ → Vec)
    (p0 p1 : Vec)
    (mu0 mu1 : ℕ → Vec)
    (W0 W1 : ℕ → Mat)
    (i k j : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    (P i k +
        mat_mul D P (mat_trans A) i k +
        mat_trans (mat_mul D P (mat_trans A)) i k +
        (1 / (B : ℝ)) * (Q1 i k - mat_outer bbar bbar i k) +
        (((B : ℝ) - 1) / (B : ℝ)) *
          mat_mul D (mat_mul D A P) (mat_trans A) i k =
      mat_mul D (mat_mul D (mat_add mat_id A) P)
          (mat_trans (mat_add mat_id A)) i k +
        (1 / (B : ℝ)) *
          (Q1 i k - mat_outer bbar bbar i k -
            mat_mul D (mat_mul D A P) (mat_trans A) i k)) ∧
    (B = 1 →
      mat_mul D (mat_mul D (mat_add mat_id A) P)
          (mat_trans (mat_add mat_id A)) i k +
        (1 / (B : ℝ)) *
          (Q1 i k - mat_outer bbar bbar i k -
            mat_mul D (mat_mul D A P) (mat_trans A) i k) =
      P i k + mat_mul D P (mat_trans A) i k +
        mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k) ∧
    (mat_trans
        (mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
          Sigma_step) i k =
      mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
        Sigma_step i k) ∧
    (sumN S_cnt
        (fun s =>
          p0 s * (W0 s i k + mu0 s i * mu0 s k) +
            p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
        sumN S_cnt (fun s => p0 s * mu0 s i + p1 s * mu1 s i) *
          sumN S_cnt (fun s => p0 s * mu0 s k + p1 s * mu1 s k) =
      sumN S_cnt
        (fun s =>
          p0 s *
              (W0 s i k +
                (mu0 s i -
                    sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
                  (mu0 s k -
                    sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k))) +
            p1 s *
              (W1 s i k +
                (mu1 s i -
                    sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
                  (mu1 s k -
                    sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k))))) ∧
    ((c_start i + acc_prefix B h_step i) *
        (c_start j + acc_prefix B h_step j) =
      c_start i * c_start j +
        c_start i * acc_prefix B h_step j +
        acc_prefix B h_step i * c_start j +
        sumN B
          (fun t =>
            acc_prefix t h_step i * h_step t j +
              h_step t i * acc_prefix t h_step j +
              h_step t i * h_step t j)) := by
  have h30 := eq30_macroscopic_noise_covariance_evolution_equivalence
    D B P A Q1 bbar i k hB hi hk hsymP
  have h45 := eq45_closed_canonical_covariance_lyapunov_symmetry
    D P A_dyn Sigma_step i k hi hk hsymP hsymS
  have h34 := eq34_two_phase_state_conditional_total_covariance
    S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass
  have h37 := eq37_markov_intra_batch_forward_backward_bridge_identity
    B c_start h_step i j
  dsimp only at h30 h45 h34 h37
  exact ⟨h30.1, h30.2, h45, h34, h37⟩
end V0001Cert
