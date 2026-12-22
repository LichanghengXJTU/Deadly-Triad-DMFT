import DMFTFoundations

noncomputable section

namespace V0087Cert

open DMFTFoundations

theorem v0087_step10_closed_macro_evolution_and_symmetry
    (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r)
    (P2 A_dyn Sigma_step : Mat) (i2 k2 : ℕ)
    (hi2 : i2 < D) (hk2 : k2 < D)
    (hsymP2 : ∀ r s, r < D → s < D → P2 r s = P2 s r)
    (hsymS2 : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (i3 k3 : ℕ)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (B2 : ℕ) (c_start : Vec) (h_step : ℕ → Vec) (i4 j4 : ℕ) :
    (let B_r := (B : ℝ);
     let R_mat := mat_mul D P (mat_trans A);
     let APA := mat_mul D (mat_mul D A P) (mat_trans A);
     let bbT := mat_outer bbar bbar;
     let I_p_A := mat_add mat_id A;
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
     (P i k + R_mat i k + mat_trans R_mat i k +
        (1 / B_r) * (Q1 i k - bbT i k) +
        ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
     (B = 1 →
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k +
        Q1 i k - bbT i k)) ∧
    (let P_next :=
       mat_add (mat_mul D (mat_mul D A_dyn P2) (mat_trans A_dyn)) Sigma_step;
     mat_trans P_next i2 k2 = P_next i2 k2) ∧
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
     sumN S_cnt (fun s =>
         p0 s * (W0 s i3 k3 + mu0 s i3 * mu0 s k3) +
           p1 s * (W1 s i3 k3 + mu1 s i3 * mu1 s k3)) -
       cbar i3 * cbar k3 =
     sumN S_cnt (fun s =>
         p0 s * (W0 s i3 k3 + (mu0 s i3 - cbar i3) * (mu0 s k3 - cbar k3)) +
           p1 s * (W1 s i3 k3 + (mu1 s i3 - cbar i3) * (mu1 s k3 - cbar k3)))) ∧
    (let C_B := acc_prefix B2 h_step;
     (c_start i4 + C_B i4) * (c_start j4 + C_B j4) =
       c_start i4 * c_start j4 + c_start i4 * C_B j4 + C_B i4 * c_start j4 +
         sumN B2 (fun kk =>
           acc_prefix kk h_step i4 * h_step kk j4 +
             h_step kk i4 * acc_prefix kk h_step j4 +
             h_step kk i4 * h_step kk j4)) := by
  have h30 := eq30_macroscopic_noise_covariance_evolution_equivalence
    D B P A Q1 bbar i k hB hi hk hsym
  have h45 := eq45_closed_canonical_covariance_lyapunov_symmetry
    D P2 A_dyn Sigma_step i2 k2 hi2 hk2 hsymP2 hsymS2
  have h34 := eq34_two_phase_state_conditional_total_covariance
    S_cnt p0 p1 mu0 mu1 W0 W1 i3 k3 hmass
  have h37 := eq37_markov_intra_batch_forward_backward_bridge_identity
    B2 c_start h_step i4 j4
  exact And.intro h30 (And.intro h45 (And.intro h34 h37))

end V0087Cert

end
