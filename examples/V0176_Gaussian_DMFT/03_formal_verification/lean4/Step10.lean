import DMFTFoundations

noncomputable section

namespace V0176Cert

open DMFTFoundations

theorem v0176_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt : ℕ)
    (P30 A30 Q1 P45 A_dyn Sigma_step : Mat)
    (bbar p0 p1 : Vec)
    (mu0 mu1 : ℕ → Vec)
    (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec)
    (i30 k30 i45 k45 i34 k34 i37 j37 : ℕ)
    (hB : 0 < B)
    (hi30 : i30 < D) (hk30 : k30 < D)
    (hsymP30 : ∀ r s, r < D → s < D → P30 r s = P30 s r)
    (hi45 : i45 < D) (hk45 : k45 < D)
    (hsymP45 : ∀ r s, r < D → s < D → P45 r s = P45 s r)
    (hsymS45 : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    (let B_r := (B : ℝ);
     let R_mat := mat_mul D P30 (mat_trans A30);
     let APA := mat_mul D (mat_mul D A30 P30) (mat_trans A30);
     let bbT := mat_outer bbar bbar;
     let I_p_A := mat_add mat_id A30;
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
     (P30 i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 + (1 / B_r) * (Q1 i30 k30 - bbT i30 k30) + ((B_r - 1) / B_r) * APA i30 k30 =
      mat_mul D (mat_mul D I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30) ∧
     (B = 1 → mat_mul D (mat_mul D I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
      P30 i30 k30 + mat_mul D P30 (mat_trans A30) i30 k30 + mat_mul D A30 P30 i30 k30 + Q1 i30 k30 - bbT i30 k30)) ∧
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P45) (mat_trans A_dyn)) Sigma_step;
     mat_trans P_next i45 k45 = P_next i45 k45) ∧
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
     sumN S_cnt (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) + p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) - cbar i34 * cbar k34 =
     sumN S_cnt (fun s => p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) + p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))) ∧
    (let C_B := acc_prefix B h_step;
     (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
     c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
     sumN B (fun k => acc_prefix k h_step i37 * h_step k j37 + h_step k i37 * acc_prefix k h_step j37 + h_step k i37 * h_step k j37)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence D B P30 A30 Q1 bbar i30 k30 hB hi30 hk30 hsymP30
  · exact eq45_closed_canonical_covariance_lyapunov_symmetry D P45 A_dyn Sigma_step i45 k45 hi45 hk45 hsymP45 hsymS45
  · exact eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i34 k34 hmass
  · exact eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i37 j37

end V0176Cert

end
