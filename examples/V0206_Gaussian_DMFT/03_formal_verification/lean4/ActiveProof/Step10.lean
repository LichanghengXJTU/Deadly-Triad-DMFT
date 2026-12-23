import DMFTFoundations

noncomputable section

namespace V0206Cert

open DMFTFoundations

theorem v0206_step10_closed_macro_evolution_and_symmetry
    (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (D2 : ℕ) (P2 A_dyn Sigma_step : Mat) (i2 k2 : ℕ)
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat) (u v : ℕ)
    (c_start : Vec) (h_step : ℕ → Vec) (r0 s0 : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ a b, a < D → b < D → P a b = P b a)
    (hi2 : i2 < D2) (hk2 : k2 < D2)
    (hsymP : ∀ a b, a < D2 → b < D2 → P2 a b = P2 b a)
    (hsymS : ∀ a b, a < D2 → b < D2 → Sigma_step a b = Sigma_step b a)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    let B_r : ℝ := (B : ℝ);
    let R_mat : Mat := mat_mul D P (mat_trans A);
    let APA : Mat := mat_mul D (mat_mul D A P) (mat_trans A);
    let bbT : Mat := mat_outer bbar bbar;
    let I_p_A : Mat := mat_add mat_id A;
    let D_eff : Mat := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
    let P_next : Mat := mat_add (mat_mul D2 (mat_mul D2 A_dyn P2) (mat_trans A_dyn)) Sigma_step;
    let cbar : Vec := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
    let C_B : Vec := acc_prefix B h_step;
    ((P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
      (B = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
        P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
    (mat_trans P_next i2 k2 = P_next i2 k2) ∧
    (sumN S_cnt (fun s => p0 s * (W0 s u v + mu0 s u * mu0 s v) + p1 s * (W1 s u v + mu1 s u * mu1 s v)) - cbar u * cbar v =
      sumN S_cnt (fun s => p0 s * (W0 s u v + (mu0 s u - cbar u) * (mu0 s v - cbar v)) + p1 s * (W1 s u v + (mu1 s u - cbar u) * (mu1 s v - cbar v)))) ∧
    ((c_start r0 + C_B r0) * (c_start s0 + C_B s0) =
      c_start r0 * c_start s0 + c_start r0 * C_B s0 + C_B r0 * c_start s0 +
      sumN B (fun kk => acc_prefix kk h_step r0 * h_step kk s0 + h_step kk r0 * acc_prefix kk h_step s0 + h_step kk r0 * h_step kk s0)) := by
  dsimp only
  have h30 := eq30_macroscopic_noise_covariance_evolution_equivalence
    D B P A Q1 bbar i k hB hi hk hsym
  have h45 := eq45_closed_canonical_covariance_lyapunov_symmetry
    D2 P2 A_dyn Sigma_step i2 k2 hi2 hk2 hsymP hsymS
  have h34 := eq34_two_phase_state_conditional_total_covariance
    S_cnt p0 p1 mu0 mu1 W0 W1 u v hmass
  have h37 := eq37_markov_intra_batch_forward_backward_bridge_identity
    B c_start h_step r0 s0
  exact ⟨h30, h45, h34, h37⟩

end V0206Cert

end
