From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0019Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0019_step01_fgf_and_rho_identity.
Check @v0019_step02_dirac_embedding_and_td_decomp.
Check @v0019_step03_multi_iteration_fourier_split.
Check @v0019_step04_gaussian_bilinear_expansion.
Check @v0019_step05_grouped_order_parameters.
Check @v0019_step06_macro_action_three_part_split.
Check @v0019_step07_causal_saddle_reduction.
Check @v0019_step08_dual_hst_and_langevin_grouping.
Check @v0019_step09_tilted_gaussian_and_wick_moments.
Check @v0019_step10_closed_macro_evolution_and_symmetry.

Theorem v0019_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
      = sumN S_cnt p_cur) /\
  (forall (N M Bbatch : nat)
         (gamma eta_w eta_pi sig_pi rho Delta R_act fstar : R)
         (phi psi : nat -> Vec) (w w_R theta_pi : Vec) (s s_next s_pi : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    sig_pi <> 0 ->
    (dirac_eval s (fun y1 : nat =>
        dirac_eval s_next (fun y2 : nat =>
          proj_V N phi w y1 + proj_V N phi w y2)) =
      proj_V N phi w s + proj_V N phi w s_next)
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j : nat => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)))
    /\
    ((eta_w / (INR Bbatch * sqrt (INR N))) *
       (INR Bbatch * (rho * Delta * proj_V N phi w s)) =
     eta_w * rho * Delta * proj_V N phi w s / sqrt (INR N))
    /\
    ((eta_pi / (INR Bbatch * sqrt (INR M))) *
       (INR Bbatch * (fstar * force_pi sig_pi rho Delta R_act * proj_V M psi theta_pi s_pi)) =
     eta_pi * fstar * force_pi sig_pi rho Delta R_act * proj_V M psi theta_pi s_pi /
       sqrt (INR M))) /\
  (forall (L N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param3)
         (aux_path : nat -> AuxFieldsB)
         (s_of s_next_of : nat -> nat -> nat),
    sumN L
      (fun n =>
         S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
           (phi n) (psi n) w_R
           (X_path n) (X_path (S n))
           (Xhat_path n) (J_path n) (aux_path n)
           (s_of n) (s_next_of n)) =
    sumN L
      (fun n =>
         S_kin_src_aux_step N M B b_mu
           (X_path n) (X_path (S n))
           (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L
      (fun n =>
         S_feature_linear_step N M B gamma cw cpi cmu
           (phi n) (psi n) w_R
           (X_path n) (Xhat_path n) (aux_path n)
           (s_of n) (s_next_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat,
    (forall i j,
        (i < N)%nat -> (j < N)%nat ->
        mat_pp KB i j = mat_pp KB j i) ->
    (forall i j,
        (i < M)%nat -> (j < M)%nat ->
        mat_ss KB i j = mat_ss KB j i) ->
    (- (1 / 2) *
       sumN K_dim (fun k =>
         (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)) /\
  (forall (B : nat)
    (Kww Knn Kpp K01 K10 Kwp : nat -> nat -> R)
    (L0 L1 Fw Lpi Lmu Fp Gw Gp : Vec)
    (kc ka : R),
    step05_Scompact B Kww Knn Kpp K01 K10 Kwp
      L0 L1 Fw Lpi Lmu Fp
    = step05_Sgrouped B Kww Knn Kpp K01 K10 Kwp
        L0 L1 Fw Lpi Lmu Fp
    /\
    (step05_Qww B Kww (fun b => kc * Gw b)
     + 2 * step05_Qwp B Kwp (fun b => kc * Gw b) (fun b => ka * Gp b)
     + step05_Qpp B Kpp (fun b => ka * Gp b)
     = kc ^ 2 * step05_Qww B Kww Gw
       + 2 * (kc * ka) * step05_Qwp B Kwp Gw Gp
       + ka ^ 2 * step05_Qpp B Kpp Gp)) /\
  (forall (N M B : nat) (KB : KernelBlocks)
  (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : nat -> R)
  (OP : CollectiveOP) (L : ConjugateOP),
    (0 < B)%nat ->
  let B_r := INR B in
  let cw := kw / sqrt B_r in
  let cpi := kpi / sqrt B_r in
  let cmu := kmu / sqrt B_r in
  H_DD OP = h_DD N KB (inv_sN^2) gamma w_R (p_w X) ->
  H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
  H_tautau OP = h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X) ->
  U_wD OP = r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
  U_wtau OP = r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
  U_piD OP = r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
  U_pitau OP = r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
  U_muD OP = r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
  U_mutau OP = r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
  B_r * Q_ww OP = sumN B (fun b => Fw b * Fw b) ->
  B_r * Q_pipi OP = sumN B (fun b => Fpi b * Fpi b) ->
  B_r * Q_mumu OP = sumN B (fun b => Fmu b * Fmu b) ->
  B_r * Q_wpi OP = sumN B (fun b => Fw b * Fpi b) ->
  B_r * Q_wmu OP = sumN B (fun b => Fw b * Fmu b) ->
  B_r * Q_pimu OP = sumN B (fun b => Fpi b * Fmu b) ->
  S_collective_pair B_r OP L +
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
  sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M : nat)
         (B_r inv_sN inv_sM gamma kw kpi kmu yD ytau Fw Fpi Fmu : R)
         (Phi Psi : Mat)
         (cw cpi cmu : Vec)
         (h r F2 H U Q dLH dLU dLQ LH LU LQ : R),
    B_r <> 0 ->
    ((B_r / 2) * (H - h) * dLH + B_r * (U - r) * dLU + (B_r / 2) * (Q - F2) * dLQ =
     (B_r / 2) * dLH * (H - h) + B_r * dLU * (U - r) + (B_r / 2) * dLQ * (Q - F2)) /\
    ((B_r / 2) * (H - h) = 0 -> H = h) /\
    (B_r * (U - r) = 0 -> U = r) /\
    ((B_r / 2) * (Q - F2) = 0 -> Q = F2) /\
    (H + Q = 0 -> U = 0 -> LH = 0 -> LQ = 0 ->
       - (H + U + Q) / 2 + LH * H + LU * U + LQ * Q = 0) /\
    (forall i : nat, (i < N)%nat ->
       step07_Vw N inv_sN Phi (step07_w_c N inv_sN Phi cw) i =
       sumN N (fun j => step07_Kphi N inv_sN Phi i j * cw j)) /\
    (forall i : nat, (i < M)%nat ->
       step07_Vw M inv_sM Psi (step07_w_c M inv_sM Psi cpi) i =
       sumN M (fun j => step07_Kpsi M inv_sM Psi i j * cpi j)) /\
    (forall i : nat, (i < M)%nat ->
       step07_Vw M inv_sM Psi (step07_w_c M inv_sM Psi cmu) i =
       sumN M (fun j => step07_Kpsi M inv_sM Psi i j * cmu j))) /\
  (forall (Hdd Hdt Htt uD utau : R) (N M : nat)
         (Xn Xnext Xhat Drift xi_step : Param3),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (((Htt / (Hdd * Htt - Hdt ^ 2)) * uD * uD
       + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * uD * utau
       + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * utau * uD
       + (Hdd / (Hdd * Htt - Hdt ^ 2)) * utau * utau)
      = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
        / (Hdd * Htt - Hdt ^ 2))
    /\
    (dot3 N M Xhat (step08_psub Xnext Xn)
       - dot3 N M Xhat Drift
       - dot3 N M Xhat xi_step
      = dot3 N M Xhat
          (step08_psub Xnext
             (step08_padd Xn (step08_padd Drift xi_step))))) /\
  (forall (Omega : Type)
         (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 > 0 ->
    (- xi ^ 2 / 2
     - (tau + sig_mu * xi) ^ 2 / sig_pi ^ 2
     + xi ^ 2
     =
     - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
       * (xi + 2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2) * tau) ^ 2
     + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2))
    /\
    (@E_val Omega (@BSN_E Omega B2)
       (fun w : Omega =>
          (mD + a_d * @BSN_Z1 Omega B2 w + b_d * @BSN_Z2 Omega B2 w) ^ 2 *
          (mtau + s_t * @BSN_Z1 Omega B2 w) ^ 2)
     =
     (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2)
     + 4 * mD * mtau * (a_d * s_t)
     + 2 * (a_d * s_t) ^ 2)) /\
  ((forall (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat),
      (0 < B)%nat -> (i < D)%nat -> (k < D)%nat ->
      (forall r s : nat, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
      let B_r := INR B in
      let R_mat := mat_mul D P (mat_trans A) in
      let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
      let bbT := mat_outer bbar bbar in
      let I_p_A := mat_add mat_id A in
      let D_eff := fun r s : nat => 1 / B_r * (Q1 r s - bbT r s - APA r s) in
      P i k + R_mat i k + mat_trans R_mat i k +
      1 / B_r * (Q1 i k - bbT i k) + (B_r - 1) / B_r * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k /\
      (B = 1%nat ->
       mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
       P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k +
       Q1 i k - bbT i k))
  /\
  (forall (D : nat) (P A Sigma : Mat) (i k : nat),
      (i < D)%nat -> (k < D)%nat ->
      (forall r s : nat, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
      (forall r s : nat, (r < D)%nat -> (s < D)%nat -> Sigma r s = Sigma s r) ->
      let P_next := mat_add (mat_mul D (mat_mul D A P) (mat_trans A)) Sigma in
      mat_trans P_next i k = P_next i k)
  /\
  step10_prop_of eq34_two_phase_state_conditional_total_covariance /\
  step10_prop_of eq37_markov_intra_batch_forward_backward_bridge_identity /\
  step10_prop_of eq32_highdim_frobenius_gram_isometry).
Proof.
  exact (conj (@v0019_step01_fgf_and_rho_identity)
    (conj (@v0019_step02_dirac_embedding_and_td_decomp)
    (conj (@v0019_step03_multi_iteration_fourier_split)
    (conj (@v0019_step04_gaussian_bilinear_expansion)
    (conj (@v0019_step05_grouped_order_parameters)
    (conj (@v0019_step06_macro_action_three_part_split)
    (conj (@v0019_step07_causal_saddle_reduction)
    (conj (@v0019_step08_dual_hst_and_langevin_grouping)
    (conj (@v0019_step09_tilted_gaussian_and_wick_moments)
    (@v0019_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
