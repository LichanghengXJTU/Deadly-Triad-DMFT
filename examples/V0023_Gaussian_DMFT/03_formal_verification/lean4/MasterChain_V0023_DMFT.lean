import DMFTFoundations
import ActiveProof.Step01
import ActiveProof.Step02
import ActiveProof.Step03
import ActiveProof.Step04
import ActiveProof.Step05
import ActiveProof.Step06
import ActiveProof.Step07
import ActiveProof.Step08
import ActiveProof.Step09
import ActiveProof.Step10

noncomputable section
namespace V0023Cert
open DMFTFoundations

#check @V0023Cert.v0023_step01_fgf_and_rho_identity
#check @V0023Cert.v0023_step02_dirac_embedding_and_td_decomp
#check @V0023Cert.v0023_step03_multi_iteration_fourier_split
#check @V0023Cert.v0023_step04_gaussian_bilinear_expansion
#check @V0023Cert.v0023_step05_grouped_order_parameters
#check @V0023Cert.v0023_step06_macro_action_three_part_split
#check @V0023Cert.v0023_step07_causal_saddle_reduction
#check @V0023Cert.v0023_step08_dual_hst_and_langevin_grouping
#check @V0023Cert.v0023_step09_tilted_gaussian_and_wick_moments
#check @V0023Cert.v0023_step10_closed_macro_evolution_and_symmetry

theorem v0023_complete_dmft_derivation_certified
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D B S_cnt : ℕ) (X_traj : Omega → ℕ → Param3)
    (P A Q1 : Mat) (bbar p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    let B_r   := (B : ℝ)
    let R_mat := mat_mul D P (mat_trans A)
    let APA   := mat_mul D (mat_mul D A P) (mat_trans A)
    let bbT   := mat_outer bbar bbar
    let I_p_A := mat_add mat_id A
    let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
    let cbar  := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
    let C_B   := acc_prefix B h_step
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
    (sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧
    ((c_start i + C_B i) * (c_start k + C_B k) =
     c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
     sumN B (fun b => acc_prefix b h_step i * h_step b k + h_step b i * acc_prefix b h_step k + h_step b i * h_step b k)) := by
  refine ⟨eq05_fgf_zero_source_normalization E L N M X_traj,
          (eq30_macroscopic_noise_covariance_evolution_equivalence D B P A Q1 bbar i k hB hi hk hsymP).1,
          eq34_two_phase_state_conditional_total_covariance S_cnt p0 p1 mu0 mu1 W0 W1 i k hmass,
          eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i k⟩

end V0023Cert
