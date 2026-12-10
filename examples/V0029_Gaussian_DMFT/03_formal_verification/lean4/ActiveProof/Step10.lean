import DMFTFoundations

noncomputable section

namespace V0029Cert
open DMFTFoundations

theorem v0029_step10_closed_macro_evolution_and_symmetry
    (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r)
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (i34 k34 : ℕ)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (B37 : ℕ) (c_start : Vec) (h_step : ℕ → Vec) (i37 j37 : ℕ) :
    (let B_r : ℝ := (B : ℝ)
     let R_mat : Mat := mat_mul D P (mat_trans A)
     let APA : Mat := mat_mul D (mat_mul D A P) (mat_trans A)
     let bbT : Mat := mat_outer bbar bbar
     let I_p_A : Mat := mat_add mat_id A
     let D_eff : Mat := (fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s))
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
     (B = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
        P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
    (let cbar : Vec := (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r))
     sumN S_cnt (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) + p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) - cbar i34 * cbar k34 =
        sumN S_cnt (fun s => p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) + p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))) ∧
    (let C_B : Vec := acc_prefix B37 h_step
     (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
        c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
        sumN B37 (fun k37 => acc_prefix k37 h_step i37 * h_step k37 j37 + h_step k37 i37 * acc_prefix k37 h_step j37 + h_step k37 i37 * h_step k37 j37)) := by
  exact And.intro
    (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k hB hi hk hsym)
    (And.intro
      (eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i34 k34 hmass)
      (eq37_markov_intra_batch_forward_backward_bridge_identity B37 c_start h_step i37 j37))

end V0029Cert
