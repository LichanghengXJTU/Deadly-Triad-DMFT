import DMFTFoundations

noncomputable section

namespace V0038Cert

open DMFTFoundations

theorem v0038_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt : ℕ) (P A Q1 : Mat) (bbar p0 p1 c_start : Vec)
    (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat) (h_step : ℕ → Vec)
    (i0 k0 i j : ℕ)
    (hB : 0 < B) (hi : i0 < D) (hk : k0 < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    (let B_r := (B : ℝ)
     let R_mat := mat_mul D P (mat_trans A)
     let APA := mat_mul D (mat_mul D A P) (mat_trans A)
     let bbT := mat_outer bbar bbar
     let I_p_A := mat_add mat_id A
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
     (P i0 k0 + R_mat i0 k0 + mat_trans R_mat i0 k0 + (1 / B_r) * (Q1 i0 k0 - bbT i0 k0) + ((B_r - 1) / B_r) * APA i0 k0 =
       mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i0 k0 + D_eff i0 k0) ∧
     (B = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i0 k0 + D_eff i0 k0 =
       P i0 k0 + mat_mul D P (mat_trans A) i0 k0 + mat_mul D A P i0 k0 + Q1 i0 k0 - bbT i0 k0)) ∧
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
     sumN S_cnt (fun s => p0 s * (W0 s i0 k0 + mu0 s i0 * mu0 s k0) + p1 s * (W1 s i0 k0 + mu1 s i0 * mu1 s k0)) - cbar i0 * cbar k0 =
     sumN S_cnt (fun s => p0 s * (W0 s i0 k0 + (mu0 s i0 - cbar i0) * (mu0 s k0 - cbar k0)) + p1 s * (W1 s i0 k0 + (mu1 s i0 - cbar i0) * (mu1 s k0 - cbar k0)))) ∧
    (let C_B := acc_prefix B h_step
     (c_start i + C_B i) * (c_start j + C_B j) =
     c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
     sumN B (fun k => acc_prefix k h_step i * h_step k j + h_step k i * acc_prefix k h_step j + h_step k i * h_step k j)) := by
  constructor
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i0 k0 hB hi hk hsym
  constructor
  · exact eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i0 k0 hmass
  · exact eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i j

end V0038Cert
