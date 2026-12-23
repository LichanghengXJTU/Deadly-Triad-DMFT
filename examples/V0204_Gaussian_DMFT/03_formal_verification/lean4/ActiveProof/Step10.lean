import DMFTFoundations

noncomputable section

namespace V0204Cert

open DMFTFoundations

theorem v0204_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt i k : ℕ)
    (P_batch A_batch Q1_batch : Mat)
    (bbar : Vec)
    (P A_dyn Sigma_step : Mat)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsymP_batch : ∀ r s, r < D → s < D → P_batch r s = P_batch s r)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    (
      (let B_r : ℝ := (B : ℝ);
       let R_mat : Mat := mat_mul D P_batch (mat_trans A_batch);
       let APA : Mat := mat_mul D (mat_mul D A_batch P_batch) (mat_trans A_batch);
       let bbT : Mat := mat_outer bbar bbar;
       let I_p_A : Mat := mat_add mat_id A_batch;
       let D_eff : Mat := fun r s => (1 / B_r) * (Q1_batch r s - bbT r s - APA r s);
       (P_batch i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1_batch i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
        mat_mul D (mat_mul D I_p_A P_batch) (mat_trans I_p_A) i k + D_eff i k) ∧
       (B = 1 → mat_mul D (mat_mul D I_p_A P_batch) (mat_trans I_p_A) i k + D_eff i k =
        P_batch i k + mat_mul D P_batch (mat_trans A_batch) i k + mat_mul D A_batch P_batch i k + Q1_batch i k - bbT i k))
      ∧
      (let P_next : Mat := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step;
       mat_trans P_next i k = P_next i k)
    )
    ∧
    (
      (let cbar : Vec := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
       sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
       sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
      ∧
      (let C_B := acc_prefix B h_step;
       (c_start i + C_B i) * (c_start k + C_B k) =
       c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
       sumN B (fun r => acc_prefix r h_step i * h_step r k + h_step r i * acc_prefix r h_step k + h_step r i * h_step r k))
    ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence D B P_batch A_batch Q1_batch bbar i k hB hi hk hsymP_batch
  · exact eq45_closed_canonical_covariance_lyapunov_symmetry D P A_dyn Sigma_step i k hi hk hsymP hsymS
  · exact eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass
  · exact eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i k

end V0204Cert

end
