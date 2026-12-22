import DMFTFoundations

noncomputable section

namespace V0088Cert

open DMFTFoundations

theorem v0088_step10_closed_macro_evolution_and_symmetry :
    ∀ (D B S_cnt : ℕ)
      (P A Q1 : Mat) (bbar : Vec)
      (P_s A_dyn Sigma_step : Mat)
      (i k : ℕ)
      (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
      (c_start : Vec) (h_step : ℕ → Vec) (i_bridge j_bridge : ℕ),
      (0 < B) →
      i < D → k < D →
      (∀ r s, r < D → s < D → P r s = P s r) →
      (∀ r s, r < D → s < D → P_s r s = P_s s r) →
      (∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r) →
      (sumN S_cnt (fun s => p0 s + p1 s) = 1) →
      ( let B_r := (B : ℝ);
        let R_mat := mat_mul D P (mat_trans A);
        let APA := mat_mul D (mat_mul D A P) (mat_trans A);
        let bbT := mat_outer bbar bbar;
        let I_p_A := mat_add mat_id A;
        let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
        (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) +
          ((B_r - 1) / B_r) * APA i k =
         mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
        (B = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
          P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k) ) ∧
      ( let P_next := mat_add (mat_mul D (mat_mul D A_dyn P_s) (mat_trans A_dyn)) Sigma_step;
        mat_trans P_next i k = P_next i k ) ∧
      ( let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
        sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
        sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))) ) ∧
      ( let C_B := acc_prefix B h_step;
        (c_start i_bridge + C_B i_bridge) * (c_start j_bridge + C_B j_bridge) =
        c_start i_bridge * c_start j_bridge + c_start i_bridge * C_B j_bridge + C_B i_bridge * c_start j_bridge +
        sumN B (fun k => acc_prefix k h_step i_bridge * h_step k j_bridge + h_step k i_bridge * acc_prefix k h_step j_bridge + h_step k i_bridge * h_step k j_bridge) ) := by
  intro D B S_cnt P A Q1 bbar P_s A_dyn Sigma_step i k p0 p1 mu0 mu1 W0 W1 c_start h_step i_bridge j_bridge hB hi hk hsymP hsymPs hsymS hmass
  constructor
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k hB hi hk hsymP
  · constructor
    · exact eq45_closed_canonical_covariance_lyapunov_symmetry D P_s A_dyn Sigma_step i k hi hk hsymPs hsymS
    · constructor
      · exact eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass
      · exact eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i_bridge j_bridge

end V0088Cert

end
