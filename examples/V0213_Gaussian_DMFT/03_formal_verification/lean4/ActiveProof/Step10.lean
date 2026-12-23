import DMFTFoundations

noncomputable section

namespace V0213Cert

open DMFTFoundations

theorem v0213_step10_closed_macro_evolution_and_symmetry
    (D B S_cnt : ℕ)
    (Pstep Astep Q1 : Mat) (bbar : Vec)
    (Pcov Adyn Sigma_step : Mat)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec)
    (i kk j : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : kk < D)
    (hsymPstep : ∀ r s, r < D → s < D → Pstep r s = Pstep s r)
    (hsymPcov : ∀ r s, r < D → s < D → Pcov r s = Pcov s r)
    (hsymSigma : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    ((let B_r := (B : ℝ); let R_mat := mat_mul D Pstep (mat_trans Astep); let APA := mat_mul D (mat_mul D Astep Pstep) (mat_trans Astep); let bbT := mat_outer bbar bbar; let I_p_A := mat_add mat_id Astep; let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s); (Pstep i kk + R_mat i kk + mat_trans R_mat i kk + (1 / B_r) * (Q1 i kk - bbT i kk) + ((B_r - 1) / B_r) * APA i kk = mat_mul D (mat_mul D I_p_A Pstep) (mat_trans I_p_A) i kk + D_eff i kk) ∧ (B = 1 → mat_mul D (mat_mul D I_p_A Pstep) (mat_trans I_p_A) i kk + D_eff i kk = Pstep i kk + mat_mul D Pstep (mat_trans Astep) i kk + mat_mul D Astep Pstep i kk + Q1 i kk - bbT i kk)) ∧
     ((let P_next := mat_add (mat_mul D (mat_mul D Adyn Pcov) (mat_trans Adyn)) Sigma_step; mat_trans P_next i kk = P_next i kk) ∧
      ((let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r); sumN S_cnt (fun s => p0 s * (W0 s i kk + mu0 s i * mu0 s kk) + p1 s * (W1 s i kk + mu1 s i * mu1 s kk)) - cbar i * cbar kk = sumN S_cnt (fun s => p0 s * (W0 s i kk + (mu0 s i - cbar i) * (mu0 s kk - cbar kk)) + p1 s * (W1 s i kk + (mu1 s i - cbar i) * (mu1 s kk - cbar kk)))) ∧
       (let C_B := acc_prefix B h_step; (c_start i + C_B i) * (c_start j + C_B j) = c_start i * c_start j + c_start i * C_B j + C_B i * c_start j + sumN B (fun k => acc_prefix k h_step i * h_step k j + h_step k i * acc_prefix k h_step j + h_step k i * h_step k j))))) := by
  constructor
  · exact eq30_macroscopic_noise_covariance_evolution_equivalence D B Pstep Astep Q1 bbar i kk hB hi hk hsymPstep
  · constructor
    · exact eq45_closed_canonical_covariance_lyapunov_symmetry D Pcov Adyn Sigma_step i kk hi hk hsymPcov hsymSigma
    · constructor
      · exact eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i kk hmass
      · exact eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i j

end V0213Cert
