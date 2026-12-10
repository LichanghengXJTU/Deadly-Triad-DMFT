import DMFTFoundations

noncomputable section

namespace V0031Cert

open DMFTFoundations

theorem v0031_step10_closed_macro_evolution_and_symmetry
    (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r)
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec)
    (W0 W1 : ℕ → Mat) (iC kC : ℕ)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (c_start : Vec) (h_step : ℕ → Vec) :
    let B_r : ℝ := (B : ℝ)
    let R_mat : Mat := mat_mul D P (mat_trans A)
    let APA : Mat := mat_mul D (mat_mul D A P) (mat_trans A)
    let bbT : Mat := mat_outer bbar bbar
    let I_p_A : Mat := mat_add mat_id A
    let D_eff : Mat := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
    let cbar : Vec := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
    let C_B : Vec := acc_prefix B h_step
    (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) +
        ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
    (B = 1 →
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k) ∧
    (sumN S_cnt (fun s => p0 s * (W0 s iC kC + mu0 s iC * mu0 s kC) +
        p1 s * (W1 s iC kC + mu1 s iC * mu1 s kC)) - cbar iC * cbar kC =
      sumN S_cnt (fun s => p0 s * (W0 s iC kC + (mu0 s iC - cbar iC) * (mu0 s kC - cbar kC)) +
        p1 s * (W1 s iC kC + (mu1 s iC - cbar iC) * (mu1 s kC - cbar kC)))) ∧
    ((c_start iC + C_B iC) * (c_start kC + C_B kC) =
      c_start iC * c_start kC + c_start iC * C_B kC + C_B iC * c_start kC +
      sumN B (fun t => acc_prefix t h_step iC * h_step t kC +
        h_step t iC * acc_prefix t h_step kC + h_step t iC * h_step t kC))
    := by
  have h30 := eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k hB hi hk hsym
  dsimp only at h30
  have h34 := eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 iC kC hmass
  dsimp only at h34
  have h37 := eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step iC kC
  dsimp only at h37
  dsimp only
  exact ⟨h30.1, h30.2, h34, h37⟩

end V0031Cert

end
