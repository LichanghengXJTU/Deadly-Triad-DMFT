import DMFTFoundations
noncomputable section
namespace V0070Cert
open DMFTFoundations

theorem v0070_step10_closed_macro_evolution_and_symmetry
    (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r)
    (Sigma_step : Mat)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (i2 k2 : ℕ)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (B2 : ℕ) (c_start : Vec) (h_step : ℕ → Vec) (i3 j3 : ℕ) :
    (let B_r := (B : ℝ);
     let R_mat := mat_mul D P (mat_trans A);
     let APA := mat_mul D (mat_mul D A P) (mat_trans A);
     let bbT := mat_outer bbar bbar;
     let I_p_A := mat_add mat_id A;
     let D_eff := (fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s));
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
       mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
     (B = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
       P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
    (let P_next := mat_add (mat_mul D (mat_mul D A P) (mat_trans A)) Sigma_step;
     mat_trans P_next i k = P_next i k) ∧
    (let cbar := (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r));
     sumN S_cnt (fun s => p0 s * (W0 s i2 k2 + mu0 s i2 * mu0 s k2) + p1 s * (W1 s i2 k2 + mu1 s i2 * mu1 s k2)) - cbar i2 * cbar k2 =
     sumN S_cnt (fun s => p0 s * (W0 s i2 k2 + (mu0 s i2 - cbar i2) * (mu0 s k2 - cbar k2)) + p1 s * (W1 s i2 k2 + (mu1 s i2 - cbar i2) * (mu1 s k2 - cbar k2)))) ∧
    (let C_B := acc_prefix B2 h_step;
     (c_start i3 + C_B i3) * (c_start j3 + C_B j3) =
     c_start i3 * c_start j3 + c_start i3 * C_B j3 + C_B i3 * c_start j3 +
     sumN B2 (fun k => acc_prefix k h_step i3 * h_step k j3 + h_step k i3 * acc_prefix k h_step j3 + h_step k i3 * h_step k j3)) := by
  have h30 := eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k hB hi hk hsym
  have h45 := eq45_closed_canonical_covariance_lyapunov_symmetry D P A Sigma_step i k hi hk hsym hsymS
  have h34 := eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i2 k2 hmass
  have h37 := eq37_markov_intra_batch_forward_backward_bridge_identity B2 c_start h_step i3 j3
  exact ⟨h30, h45, h34, h37⟩

end V0070Cert
