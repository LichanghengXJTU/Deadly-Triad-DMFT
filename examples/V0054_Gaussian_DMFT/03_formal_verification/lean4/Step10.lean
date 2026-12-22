import DMFTFoundations

noncomputable section

namespace V0054Cert

open DMFTFoundations

theorem v0054_step10_closed_macro_evolution_and_symmetry
    (D1 B1 : ℕ) (P1 A1 Q1 : Mat) (bbar1 : Vec) (i1 k1 : ℕ)
    (hB1 : 0 < B1) (hi1 : i1 < D1) (hk1 : k1 < D1)
    (hsymP1 : ∀ r s, r < D1 → s < D1 → P1 r s = P1 s r)
    (D2 : ℕ) (P2 A_dyn Sigma_step : Mat) (i2 k2 : ℕ)
    (hi2 : i2 < D2) (hk2 : k2 < D2)
    (hsymP2 : ∀ r s, r < D2 → s < D2 → P2 r s = P2 s r)
    (hsymS : ∀ r s, r < D2 → s < D2 → Sigma_step r s = Sigma_step s r)
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (i3 k3 : ℕ)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (Bbridge : ℕ) (c_start : Vec) (h_step : ℕ → Vec) (i4 j4 : ℕ) :
    ((let B_r : ℝ := (B1 : ℝ)
      let R_mat : Mat := mat_mul D1 P1 (mat_trans A1)
      let APA : Mat := mat_mul D1 (mat_mul D1 A1 P1) (mat_trans A1)
      let bbT : Mat := mat_outer bbar1 bbar1
      let I_p_A : Mat := mat_add mat_id A1
      let D_eff : Mat := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
      (P1 i1 k1 + R_mat i1 k1 + mat_trans R_mat i1 k1 +
          (1 / B_r) * (Q1 i1 k1 - bbT i1 k1) +
          ((B_r - 1) / B_r) * APA i1 k1 =
        mat_mul D1 (mat_mul D1 I_p_A P1) (mat_trans I_p_A) i1 k1 +
          D_eff i1 k1) ∧
      (B1 = 1 →
        mat_mul D1 (mat_mul D1 I_p_A P1) (mat_trans I_p_A) i1 k1 +
            D_eff i1 k1 =
          P1 i1 k1 + mat_mul D1 P1 (mat_trans A1) i1 k1 +
            mat_mul D1 A1 P1 i1 k1 + Q1 i1 k1 - bbT i1 k1))
     ∧
     (let P_next : Mat :=
        mat_add (mat_mul D2 (mat_mul D2 A_dyn P2) (mat_trans A_dyn)) Sigma_step
      mat_trans P_next i2 k2 = P_next i2 k2)
     ∧
     (let cbar : ℕ → ℝ := fun r =>
        sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
      sumN S_cnt (fun s =>
          p0 s * (W0 s i3 k3 + mu0 s i3 * mu0 s k3) +
          p1 s * (W1 s i3 k3 + mu1 s i3 * mu1 s k3)) -
          cbar i3 * cbar k3 =
        sumN S_cnt (fun s =>
          p0 s * (W0 s i3 k3 + (mu0 s i3 - cbar i3) * (mu0 s k3 - cbar k3)) +
          p1 s * (W1 s i3 k3 + (mu1 s i3 - cbar i3) * (mu1 s k3 - cbar k3))))
     ∧
     (let C_B : Vec := acc_prefix Bbridge h_step
      (c_start i4 + C_B i4) * (c_start j4 + C_B j4) =
        c_start i4 * c_start j4 + c_start i4 * C_B j4 +
          C_B i4 * c_start j4 +
          sumN Bbridge (fun k =>
            acc_prefix k h_step i4 * h_step k j4 +
            h_step k i4 * acc_prefix k h_step j4 +
            h_step k i4 * h_step k j4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence
      D1 B1 P1 A1 Q1 bbar1 i1 k1 hB1 hi1 hk1 hsymP1
  · exact eq45_closed_canonical_covariance_lyapunov_symmetry
      D2 P2 A_dyn Sigma_step i2 k2 hi2 hk2 hsymP2 hsymS
  · exact eq34_two_phase_state_conditional_total_covariance
      S_cnt p0 p1 mu0 mu1 W0 W1 i3 k3 hmass
  · exact eq37_markov_intra_batch_forward_backward_bridge_identity
      Bbridge c_start h_step i4 j4

end V0054Cert

end
