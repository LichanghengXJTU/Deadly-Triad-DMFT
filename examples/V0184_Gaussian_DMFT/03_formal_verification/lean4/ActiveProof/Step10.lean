import DMFTFoundations

noncomputable section

namespace V0184Cert

open DMFTFoundations

theorem v0184_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt : ℕ)
    (P A_dyn Sigma_step Q1 : Mat) (bbar : Vec)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec) (i j : ℕ)
    (hB : 0 < B) (hi : i < D) (hj : j < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    (let B_r := (B : ℝ)
     let R_mat := mat_mul D P (mat_trans A_dyn)
     let APA := mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)
     let bbT := mat_outer bbar bbar
     let I_p_A := mat_add mat_id A_dyn
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
     (P i j + R_mat i j + mat_trans R_mat i j +
        (1 / B_r) * (Q1 i j - bbT i j) +
        ((B_r - 1) / B_r) * APA i j =
       mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i j + D_eff i j) ∧
     (B = 1 →
       mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i j + D_eff i j =
       P i j + mat_mul D P (mat_trans A_dyn) i j +
         mat_mul D A_dyn P i j + Q1 i j - bbT i j))
    ∧
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step
     mat_trans P_next i j = P_next i j)
    ∧
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
     sumN S_cnt (fun s =>
         p0 s * (W0 s i j + mu0 s i * mu0 s j) +
         p1 s * (W1 s i j + mu1 s i * mu1 s j)) - cbar i * cbar j =
     sumN S_cnt (fun s =>
         p0 s * (W0 s i j + (mu0 s i - cbar i) * (mu0 s j - cbar j)) +
         p1 s * (W1 s i j + (mu1 s i - cbar i) * (mu1 s j - cbar j))))
    ∧
    (let C_B := acc_prefix B h_step
     (c_start i + C_B i) * (c_start j + C_B j) =
     c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
     sumN B (fun k =>
       acc_prefix k h_step i * h_step k j +
       h_step k i * acc_prefix k h_step j +
       h_step k i * h_step k j)) :=
  ⟨eq30_macroscopic_noise_covariance_evolution_equivalence
      D B P A_dyn Q1 bbar i j hB hi hj hsymP,
   eq45_closed_canonical_covariance_lyapunov_symmetry
      D P A_dyn Sigma_step i j hi hj hsymP hsymS,
   eq34_two_phase_state_conditional_total_covariance
      S_cnt p0 p1 mu0 mu1 W0 W1 i j hmass,
   eq37_markov_intra_batch_forward_backward_bridge_identity
      B c_start h_step i j⟩

end V0184Cert
