import DMFTFoundations

noncomputable section

namespace V0156Cert

open DMFTFoundations

theorem v0156_step10_closed_macro_evolution_and_symmetry
    (D B : ℕ)
    (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hPsym : ∀ r s, r < D → s < D → P r s = P s r)
    (D_sym : ℕ)
    (P_sym A_dyn Sigma_step : Mat) (i_sym k_sym : ℕ)
    (hi_sym : i_sym < D_sym) (hk_sym : k_sym < D_sym)
    (hP_sym : ∀ r s, r < D_sym → s < D_sym → P_sym r s = P_sym s r)
    (hSig_sym : ∀ r s, r < D_sym → s < D_sym → Sigma_step r s = Sigma_step s r)
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (i_cov k_cov : ℕ) (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (B_bridge : ℕ) (c_start : Vec) (h_step : ℕ → Vec) (i_br j_br : ℕ) :
    (let B_r := (B : ℝ);
        let R_mat := mat_mul D P (mat_trans A);
        let APA := mat_mul D (mat_mul D A P) (mat_trans A);
        let bbT := mat_outer bbar bbar;
        let I_p_A := mat_add mat_id A;
        let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
        (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
          mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
        (B = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
          P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
    (let P_next := mat_add (mat_mul D_sym (mat_mul D_sym A_dyn P_sym) (mat_trans A_dyn)) Sigma_step;
        mat_trans P_next i_sym k_sym = P_next i_sym k_sym) ∧
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
        sumN S_cnt (fun s => p0 s * (W0 s i_cov k_cov + mu0 s i_cov * mu0 s k_cov) + p1 s * (W1 s i_cov k_cov + mu1 s i_cov * mu1 s k_cov)) - cbar i_cov * cbar k_cov =
        sumN S_cnt (fun s => p0 s * (W0 s i_cov k_cov + (mu0 s i_cov - cbar i_cov) * (mu0 s k_cov - cbar k_cov)) + p1 s * (W1 s i_cov k_cov + (mu1 s i_cov - cbar i_cov) * (mu1 s k_cov - cbar k_cov)))) ∧
    (let C_B := acc_prefix B_bridge h_step;
        (c_start i_br + C_B i_br) * (c_start j_br + C_B j_br) =
        c_start i_br * c_start j_br + c_start i_br * C_B j_br + C_B i_br * c_start j_br +
        sumN B_bridge (fun k => acc_prefix k h_step i_br * h_step k j_br + h_step k i_br * acc_prefix k h_step j_br + h_step k i_br * h_step k j_br)) := by
  constructor
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k hB hi hk hPsym
  · constructor
    · exact eq45_closed_canonical_covariance_lyapunov_symmetry D_sym P_sym A_dyn Sigma_step i_sym k_sym hi_sym hk_sym hP_sym hSig_sym
    · constructor
      · exact eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i_cov k_cov hmass
      · exact eq37_markov_intra_batch_forward_backward_bridge_identity B_bridge c_start h_step i_br j_br

end V0156Cert
