import DMFTFoundations

noncomputable section

namespace V0211Cert

open DMFTFoundations

theorem v0211_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt : ℕ) (P A Q1 A_dyn Sigma_step : Mat) (bbar : Vec)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec) (i k_idx j : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k_idx < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    (let B_r := (B : ℝ);
     let R_mat := mat_mul D P (mat_trans A);
     let APA := mat_mul D (mat_mul D A P) (mat_trans A);
     let bbT := mat_outer bbar bbar;
     let I_p_A := mat_add mat_id A;
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
     (P i k_idx + R_mat i k_idx + mat_trans R_mat i k_idx +
          (1 / B_r) * (Q1 i k_idx - bbT i k_idx) +
          ((B_r - 1) / B_r) * APA i k_idx =
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k_idx +
          D_eff i k_idx) ∧
      (B = 1 →
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k_idx +
            D_eff i k_idx =
          P i k_idx + mat_mul D P (mat_trans A) i k_idx +
            mat_mul D A P i k_idx + Q1 i k_idx - bbT i k_idx)) ∧
    (let P_next :=
       mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
         Sigma_step;
     mat_trans P_next i k_idx = P_next i k_idx) ∧
    (let cbar := fun r =>
       sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
     sumN S_cnt
         (fun s =>
           p0 s * (W0 s i k_idx + mu0 s i * mu0 s k_idx) +
             p1 s * (W1 s i k_idx + mu1 s i * mu1 s k_idx)) -
         cbar i * cbar k_idx =
       sumN S_cnt
         (fun s =>
           p0 s *
               (W0 s i k_idx +
                 (mu0 s i - cbar i) * (mu0 s k_idx - cbar k_idx)) +
             p1 s *
               (W1 s i k_idx +
                 (mu1 s i - cbar i) * (mu1 s k_idx - cbar k_idx)))) ∧
    (let C_B := acc_prefix B h_step;
     (c_start i + C_B i) * (c_start j + C_B j) =
       c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
         sumN B
           (fun k =>
             acc_prefix k h_step i * h_step k j +
               h_step k i * acc_prefix k h_step j +
               h_step k i * h_step k j)) := by
  refine ⟨?_, ?_⟩
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence
      D B P A Q1 bbar i k_idx hB hi hk hsymP
  · refine ⟨?_, ?_⟩
    · exact eq45_closed_canonical_covariance_lyapunov_symmetry
        D P A_dyn Sigma_step i k_idx hi hk hsymP hsymS
    · refine ⟨?_, ?_⟩
      · exact eq34_two_phase_state_conditional_total_covariance
          S_cnt p0 p1 mu0 mu1 W0 W1 i k_idx hmass
      · exact eq37_markov_intra_batch_forward_backward_bridge_identity
          B c_start h_step i j

end V0211Cert
