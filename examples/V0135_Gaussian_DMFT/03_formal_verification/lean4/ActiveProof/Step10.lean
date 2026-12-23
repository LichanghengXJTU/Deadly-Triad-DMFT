import DMFTFoundations

noncomputable section

namespace V0135Cert

open DMFTFoundations

theorem v0135_step10_closed_macro_evolution_and_symmetry
    (S D B i k j : ℕ)
    (P A Q1 P2 A_dyn Sigma_step : Mat)
    (bbar p0 p1 c_start : Vec)
    (mu0 mu1 : ℕ → Vec)
    (W0 W1 : ℕ → Mat)
    (h_step : ℕ → Vec)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r)
    (hPSym : ∀ r s, r < D → s < D → P2 r s = P2 s r)
    (hSigSym : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S (fun s => p0 s + p1 s) = 1) :
    let B_r := (B : ℝ);
    let R_mat := mat_mul D P (mat_trans A);
    let APA := mat_mul D (mat_mul D A P) (mat_trans A);
    let bbT := mat_outer bbar bbar;
    let I_p_A := mat_add mat_id A;
    let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
    let P_next := mat_add (mat_mul D (mat_mul D A_dyn P2) (mat_trans A_dyn)) Sigma_step;
    let cbar := fun r => sumN S (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
    let C_B := acc_prefix B h_step;
    (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
    (B = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k) ∧
    (mat_trans P_next i k = P_next i k) ∧
    (sumN S (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
        cbar i * cbar k =
      sumN S (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
        p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧
    ((c_start i + C_B i) * (c_start j + C_B j) =
      c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
      sumN B (fun l => acc_prefix l h_step i * h_step l j +
        h_step l i * acc_prefix l h_step j + h_step l i * h_step l j)) := by
  have h30 := eq30_macroscopic_noise_covariance_evolution_equivalence
    D B P A Q1 bbar i k hB hi hk hsym
  have h45 := eq45_closed_canonical_covariance_lyapunov_symmetry
    D P2 A_dyn Sigma_step i k hi hk hPSym hSigSym
  have h34 := eq34_two_phase_state_conditional_total_covariance
    S p0 p1 mu0 mu1 W0 W1 i k hmass
  have h37 := eq37_markov_intra_batch_forward_backward_bridge_identity
    B c_start h_step i j
  dsimp only at h30 h45 h34 h37 ⊢
  exact And.intro h30.1 (And.intro h30.2 (And.intro h45 (And.intro h34 h37)))

end V0135Cert
