import DMFTFoundations

noncomputable section

namespace V0201Cert

open DMFTFoundations

theorem v0201_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt i k j : ℕ)
    (P A Q1 : Mat) (bbar : Vec)
    (A_dyn Sigma_step : Mat)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    let B_r : ℝ := (B : ℝ);
    let R_mat : Mat := mat_mul D P (mat_trans A);
    let APA : Mat := mat_mul D (mat_mul D A P) (mat_trans A);
    let bbT : Mat := mat_outer bbar bbar;
    let I_p_A : Mat := mat_add mat_id A;
    let D_eff : ℕ → ℕ → ℝ := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
    let P_next : Mat := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step;
    let cbar : Vec := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
    let C_B : Vec := acc_prefix B h_step;
    ((P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
      (B = 1 →
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
          P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
    (mat_trans P_next i k = P_next i k) ∧
    (sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
      sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧
    ((c_start i + C_B i) * (c_start j + C_B j) =
      c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
        sumN B (fun t => acc_prefix t h_step i * h_step t j + h_step t i * acc_prefix t h_step j + h_step t i * h_step t j)) := by
  have h30 :
      let B_r := (B : ℝ);
      let R_mat := mat_mul D P (mat_trans A);
      let APA := mat_mul D (mat_mul D A P) (mat_trans A);
      let bbT := mat_outer bbar bbar;
      let I_p_A := mat_add mat_id A;
      let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
      (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
      (B = 1 →
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
          P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k) :=
    eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k hB hi hk hsymP
  have h45 :
      let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step;
      mat_trans P_next i k = P_next i k :=
    eq45_closed_canonical_covariance_lyapunov_symmetry D P A_dyn Sigma_step i k hi hk hsymP hsymS
  have h34 :
      let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
      sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
        sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))) :=
    eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass
  have h37 :
      let C_B := acc_prefix B h_step;
      (c_start i + C_B i) * (c_start j + C_B j) =
        c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
          sumN B (fun t => acc_prefix t h_step i * h_step t j + h_step t i * acc_prefix t h_step j + h_step t i * h_step t j) :=
    eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i j
  exact ⟨h30, h45, h34, h37⟩

end V0201Cert
