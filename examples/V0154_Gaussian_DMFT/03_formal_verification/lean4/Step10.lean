import DMFTFoundations

noncomputable section

namespace V0154Cert

open DMFTFoundations

theorem v0154_step10_closed_macro_evolution_and_symmetry :
    ∀ (D Bbatch S_cnt Bbr : ℕ)
      (P A Q1 A_dyn Sigma_step : Mat)
      (bbar c_start : Vec)
      (i k i37 j37 : ℕ),
      0 < Bbatch →
      i < D →
      k < D →
      (∀ r s, r < D → s < D → P r s = P s r) →
      (∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r) →
      ∀ (p0 p1 : Vec)
        (mu0 mu1 : ℕ → Vec)
        (W0 W1 : ℕ → Mat),
        sumN S_cnt (fun s => p0 s + p1 s) = 1 →
        ∀ (h_step : ℕ → Vec),
          (P i k
            + mat_mul D P (mat_trans A) i k
            + mat_trans (mat_mul D P (mat_trans A)) i k
            + (1 / (Bbatch : ℝ)) * (Q1 i k - mat_outer bbar bbar i k)
            + (((Bbatch : ℝ) - 1) / (Bbatch : ℝ)) *
                mat_mul D (mat_mul D A P) (mat_trans A) i k
            =
            mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k
              + (1 / (Bbatch : ℝ)) *
                  (Q1 i k - mat_outer bbar bbar i k - mat_mul D (mat_mul D A P) (mat_trans A) i k))
          ∧
          (Bbatch = 1 →
            mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k
              + (1 / (Bbatch : ℝ)) *
                  (Q1 i k - mat_outer bbar bbar i k - mat_mul D (mat_mul D A P) (mat_trans A) i k)
            =
            P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k)
          ∧
          (mat_trans (mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step) i k
           =
           mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step i k)
          ∧
          (sumN S_cnt (fun s =>
               p0 s * (W0 s i k + mu0 s i * mu0 s k)
               + p1 s * (W1 s i k + mu1 s i * mu1 s k))
           -
           (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) i *
           (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) k
           =
           sumN S_cnt (fun s =>
             p0 s * (W0 s i k
               + (mu0 s i - (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) i)
                   * (mu0 s k - (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) k))
             + p1 s * (W1 s i k
               + (mu1 s i - (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) i)
                   * (mu1 s k - (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) k))))
          ∧
          ((c_start i37 + acc_prefix Bbr h_step i37) * (c_start j37 + acc_prefix Bbr h_step j37)
           =
           c_start i37 * c_start j37
             + c_start i37 * acc_prefix Bbr h_step j37
             + acc_prefix Bbr h_step i37 * c_start j37
             + sumN Bbr (fun k37 =>
                 acc_prefix k37 h_step i37 * h_step k37 j37
                 + h_step k37 i37 * acc_prefix k37 h_step j37
                 + h_step k37 i37 * h_step k37 j37)) := by
  intro D Bbatch S_cnt Bbr P A Q1 A_dyn Sigma_step bbar c_start i k i37 j37 hB hi hk hsymP hsymS p0 p1 mu0 mu1 W0 W1 hmass h_step
  have h30 := eq30_macroscopic_noise_covariance_evolution_equivalence D Bbatch P A Q1 bbar i k hB hi hk hsymP
  have h45 := eq45_closed_canonical_covariance_lyapunov_symmetry D P A_dyn Sigma_step i k hi hk hsymP hsymS
  have h34 := eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass
  have h37 := eq37_markov_intra_batch_forward_backward_bridge_identity Bbr c_start h_step i37 j37
  constructor
  · exact h30.1
  constructor
  · intro hB1
    exact h30.2 hB1
  constructor
  · exact h45
  constructor
  · exact h34
  · exact h37

end V0154Cert
