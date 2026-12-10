import DMFTFoundations
noncomputable section
namespace V0017Cert
open DMFTFoundations

theorem v0017_step10_closed_macro_evolution_and_symmetry
    (D B_noise S_cnt B_bridge : ℕ) (P A Q1 : Mat) (bbar : Vec)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec)
    (i_noise k_noise i_cov k_cov i_bridge j_bridge : ℕ)
    (hB : 0 < B_noise) (hi : i_noise < D) (hk : k_noise < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    (let B_r := (B_noise : ℝ);
     let R_mat := mat_mul D P (mat_trans A);
     let APA := mat_mul D (mat_mul D A P) (mat_trans A);
     let bbT := mat_outer bbar bbar;
     let I_p_A := mat_add mat_id A;
     let D_eff := (fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s));
     (P i_noise k_noise + R_mat i_noise k_noise + mat_trans R_mat i_noise k_noise + (1 / B_r) * (Q1 i_noise k_noise - bbT i_noise k_noise) + ((B_r - 1) / B_r) * APA i_noise k_noise =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i_noise k_noise + D_eff i_noise k_noise) ∧
     (B_noise = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i_noise k_noise + D_eff i_noise k_noise =
      P i_noise k_noise + mat_mul D P (mat_trans A) i_noise k_noise + mat_mul D A P i_noise k_noise + Q1 i_noise k_noise - bbT i_noise k_noise)) ∧
    ((let cbar := (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r));
      sumN S_cnt (fun s => p0 s * (W0 s i_cov k_cov + mu0 s i_cov * mu0 s k_cov) + p1 s * (W1 s i_cov k_cov + mu1 s i_cov * mu1 s k_cov)) - cbar i_cov * cbar k_cov =
      sumN S_cnt (fun s => p0 s * (W0 s i_cov k_cov + (mu0 s i_cov - cbar i_cov) * (mu0 s k_cov - cbar k_cov)) + p1 s * (W1 s i_cov k_cov + (mu1 s i_cov - cbar i_cov) * (mu1 s k_cov - cbar k_cov)))) ∧
     (let C_B := acc_prefix B_bridge h_step;
      (c_start i_bridge + C_B i_bridge) * (c_start j_bridge + C_B j_bridge) =
      c_start i_bridge * c_start j_bridge + c_start i_bridge * C_B j_bridge + C_B i_bridge * c_start j_bridge +
      sumN B_bridge (fun k => acc_prefix k h_step i_bridge * h_step k j_bridge + h_step k i_bridge * acc_prefix k h_step j_bridge + h_step k i_bridge * h_step k j_bridge))) := by
  exact ⟨eq30_macroscopic_noise_covariance_evolution_equivalence D B_noise P A Q1 bbar i_noise k_noise hB hi hk hsym,
         ⟨eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i_cov k_cov hmass,
          eq37_markov_intra_batch_forward_backward_bridge_identity B_bridge c_start h_step i_bridge j_bridge⟩⟩
end V0017Cert
