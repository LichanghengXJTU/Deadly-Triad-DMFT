import DMFTFoundations

noncomputable section

namespace V0264Cert

open DMFTFoundations

theorem v0264_step10_closed_macro_evolution_and_symmetry
    (D30 B30 : ℕ) (P30 A30 Q1_30 : Mat) (bbar30 : Vec) (i30 k30 : ℕ)
    (hB30 : 0 < B30) (hi30 : i30 < D30) (hk30 : k30 < D30)
    (hsymP30 : ∀ r s, r < D30 → s < D30 → P30 r s = P30 s r)
    (D45 : ℕ) (P45 A_dyn45 Sigma45 : Mat) (i45 k45 : ℕ)
    (hi45 : i45 < D45) (hk45 : k45 < D45)
    (hsymP45 : ∀ r s, r < D45 → s < D45 → P45 r s = P45 s r)
    (hsymS45 : ∀ r s, r < D45 → s < D45 → Sigma45 r s = Sigma45 s r)
    (S_cnt34 : ℕ) (p0_34 p1_34 : Vec) (mu0_34 mu1_34 : ℕ → Vec)
    (W0_34 W1_34 : ℕ → Mat) (i34 k34 : ℕ)
    (hmass34 : sumN S_cnt34 (fun s => p0_34 s + p1_34 s) = 1)
    (B37 : ℕ) (c_start37 : Vec) (h_step37 : ℕ → Vec) (i37 j37 : ℕ) :
    (let B_r := (B30 : ℝ);
     let R_mat := mat_mul D30 P30 (mat_trans A30);
     let APA := mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30);
     let bbT := mat_outer bbar30 bbar30;
     let I_p_A := mat_add mat_id A30;
     let D_eff := fun r s => (1 / B_r) * (Q1_30 r s - bbT r s - APA r s);
     (P30 i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 + (1 / B_r) * (Q1_30 i30 k30 - bbT i30 k30) + ((B_r - 1) / B_r) * APA i30 k30 =
      mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30) ∧
     (B30 = 1 → mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
      P30 i30 k30 + mat_mul D30 P30 (mat_trans A30) i30 k30 + mat_mul D30 A30 P30 i30 k30 + Q1_30 i30 k30 - bbT i30 k30)) ∧
    ((let P_next := mat_add (mat_mul D45 (mat_mul D45 A_dyn45 P45) (mat_trans A_dyn45)) Sigma45;
      mat_trans P_next i45 k45 = P_next i45 k45) ∧
     ((let cbar := fun r => sumN S_cnt34 (fun s => p0_34 s * mu0_34 s r + p1_34 s * mu1_34 s r);
       sumN S_cnt34 (fun s => p0_34 s * (W0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34) + p1_34 s * (W1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34)) - cbar i34 * cbar k34 =
       sumN S_cnt34 (fun s => p0_34 s * (W0_34 s i34 k34 + (mu0_34 s i34 - cbar i34) * (mu0_34 s k34 - cbar k34)) + p1_34 s * (W1_34 s i34 k34 + (mu1_34 s i34 - cbar i34) * (mu1_34 s k34 - cbar k34)))) ∧
      (let C_B := acc_prefix B37 h_step37;
       (c_start37 i37 + C_B i37) * (c_start37 j37 + C_B j37) =
       c_start37 i37 * c_start37 j37 + c_start37 i37 * C_B j37 + C_B i37 * c_start37 j37 +
       sumN B37 (fun k => acc_prefix k h_step37 i37 * h_step37 k j37 + h_step37 k i37 * acc_prefix k h_step37 j37 + h_step37 k i37 * h_step37 k j37)))) := by
  constructor
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence D30 B30 P30 A30 Q1_30 bbar30 i30 k30 hB30 hi30 hk30 hsymP30
  · constructor
    · exact eq45_closed_canonical_covariance_lyapunov_symmetry D45 P45 A_dyn45 Sigma45 i45 k45 hi45 hk45 hsymP45 hsymS45
    · constructor
      · exact eq34_two_phase_state_conditional_total_covariance S_cnt34 p0_34 p1_34 mu0_34 mu1_34 W0_34 W1_34 i34 k34 hmass34
      · exact eq37_markov_intra_batch_forward_backward_bridge_identity B37 c_start37 h_step37 i37 j37

end V0264Cert

end
