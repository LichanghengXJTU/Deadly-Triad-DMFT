From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0231Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0231_ngq_step01_markov_trace_fgf.
Check @v0231_ngq_step02_dirac_and_kesten_step.
Check @v0231_ngq_step03_fourier_trace_split.
Check @v0231_ngq_step04_trace_36_term_expansion.
Check @v0231_ngq_step05_trace_Q_parameters.
Check @v0231_ngq_step06_weighted_macro_split.
Check @v0231_ngq_step07_kernel_span_projection.
Check @v0231_ngq_step08_functional_measure_pushforward.
Check @v0231_ngq_step09_compact_measure_pole_elimination.
Check @v0231_ngq_step10_frechet_covariance_evolution.
Check @v0231_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0231_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur)
    /\ (FGF_Z E L N M X_traj zero_sources = mkC 1 0)) /\
  (forall (Fcur rho Delta sig_pi k0 Ract gamma inext : R),
    sig_pi ^ 2 <> 0 ->
    dirac_eval 0
      (fun _ : R =>
        (Fcur * rho * Delta * sig_pi ^ 2 + k0 * rho * Delta * Ract) / sig_pi ^ 2)
    = Fcur * (rho * Delta) + k0 * (rho * Delta * Ract / sig_pi ^ 2)
    /\
    (inext + gamma * rho * Fcur) ^ 2
    = inext ^ 2 + 2 * gamma * inext * rho * Fcur
      + gamma ^ 2 * rho ^ 2 * Fcur ^ 2) /\
  (forall (L N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param3)
         (aux_path : nat -> AuxFieldsB)
         (s_of s_next_of : nat -> nat -> nat),
    sumN L
      (fun n =>
         S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
           (phi n) (psi n) w_R
           (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
           (aux_path n) (s_of n) (s_next_of n)) =
    sumN L
      (fun n =>
         S_kin_src_aux_step N M B b_mu
           (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
           (aux_path n)) +
    sumN L
      (fun n =>
         S_feature_linear_step N M B gamma cw cpi cmu
           (phi n) (psi n) w_R
           (X_path n) (Xhat_path n) (aux_path n)
           (s_of n) (s_next_of n))) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B : nat) (F rho Delta k0 Rf : nat -> R)
         (K : nat -> nat -> R) (sig_pi2 inv_sig : R),
    inv_sig = / sig_pi2 ->
    ( sumN B (fun b =>
        sumN B (fun c =>
          (F b * rho b * Delta b) *
          (F c * rho c * Delta c) * K b c))
      = sumN B (fun b =>
        sumN B (fun c =>
          (F b * F c * rho b * rho c * Delta b * Delta c) * K b c)) ) /\
    ( sumN B (fun b =>
        sumN B (fun c =>
          (k0 b * rho b * Delta b * (Rf b * inv_sig)) *
          (k0 c * rho c * Delta c * (Rf c * inv_sig)) * K b c))
      = sumN B (fun b =>
        sumN B (fun c =>
          (k0 b * k0 c * rho b * rho c * Delta b * Delta c *
           (Rf b * Rf c * (inv_sig * inv_sig))) * K b c)) ) /\
    ( (1 / 2) * sumN B (fun b =>
        sumN B (fun c =>
          ((F b * rho b * Delta b) *
           (k0 c * rho c * Delta c * (Rf c * inv_sig)) +
           (k0 b * rho b * Delta b * (Rf b * inv_sig)) *
           (F c * rho c * Delta c)) * K b c))
      = (1 / 2) * sumN B (fun b =>
        sumN B (fun c =>
          (F b * k0 c * rho b * rho c * Delta b * Delta c *
             (Rf c * inv_sig) +
           k0 b * F c * rho b * rho c * Delta b * Delta c *
             (Rf b * inv_sig)) * K b c)) )) /\
  (forall (N M B : nat) (KB : KernelBlocks)
         (inv_sN inv_sM gamma kw kpi kmu : R)
         (w_R : Vec) (X Xhat : Param3)
         (yD ytau Fw Fpi Fmu : nat -> R)
         (OP : CollectiveOP) (L : ConjugateOP),
    (0 < B)%nat ->
    H_DD OP = h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X) ->
    H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
    H_tautau OP = h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X) ->
    U_wD OP = r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
    U_wtau OP = r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
    U_piD OP = r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
    U_pitau OP = r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
    U_muD OP = r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
    U_mutau OP = r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
    INR B * Q_ww OP = sumN B (fun b => Fw b * Fw b) ->
    INR B * Q_pipi OP = sumN B (fun b => Fpi b * Fpi b) ->
    INR B * Q_mumu OP = sumN B (fun b => Fmu b * Fmu b) ->
    INR B * Q_wpi OP = sumN B (fun b => Fw b * Fpi b) ->
    INR B * Q_wmu OP = sumN B (fun b => Fw b * Fmu b) ->
    INR B * Q_pimu OP = sumN B (fun b => Fpi b * Fmu b) ->
    S_collective_pair (INR B) OP L +
    S_AC_exponent N M KB (INR B) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN B
      (fun b =>
         S_traj_single_exponent
           (kw / sqrt (INR B))
           (kpi / sqrt (INR B))
           (kmu / sqrt (INR B))
           (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B
      (fun b =>
         S_GA_expanded_RHS N M KB
           (kw / sqrt (INR B))
           (Fw b) (yD b) inv_sN gamma
           (kpi / sqrt (INR B))
           (Fpi b)
           (kmu / sqrt (INR B))
           (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (Sdim N : nat) (inv_sN inv_N : R) (Phi : Mat) (c : Vec),
    inv_sN * inv_sN = inv_N ->
    forall s : nat,
      inv_sN * sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
      = sumN Sdim (fun t : nat => gram_from_Phi N inv_N Phi s t * c t)) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Q S_cnt : nat) (wq : Vec)
         (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec) (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    let detH := Hdd * Htt - Hdt ^ 2 in
    let aD := (Htt * uD - Hdt * utau) / detH in
    let atau := (- Hdt * uD + Hdd * utau) / detH in
    (
      (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                    - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
       - (1 / 2) * (uD * aD + utau * atau)
       = - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
      (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau
       = yD * uD + ytau * utau) /\
      (- (1 / 2) * (uD * aD + utau * atau)
       = - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
    ) /\
    (
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i))
        = sumN Q (fun q => wq q * z_next q i) /\
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k)))
        = sumN Q (fun q => wq q * (z_next q i * z_next q k))
    )) /\
  (forall (Q : nat) (wq fq : nat -> R) (tau xi sig_mu sig_pi B_tau : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> fq q <= (5 / 4) * exp ((25 / 18) * B_tau ^ 2)) ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    Rabs tau <= B_tau ->
    ( - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
      = - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2)
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) )
    /\ ( (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
         = - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2)
           + (25 / 18) * tau ^ 2 )
    /\ ( - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
         <= B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) )
    /\ ( sumN Q (fun q => wq q * fq q)
         <= (5 / 4) * exp ((25 / 18) * B_tau ^ 2) )) /\
  (forall (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat),
    let z_bar := fun r => sumN Q (fun q => wq q * z q r) in
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
    let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
    let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
    let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
    (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) * ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
    (M_next k i = M_next i k)) /\
  (forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R) (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
    let omega_raw := fun q =>
      quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
    let Z_norm := sumN Q omega_raw in
    let w_R_q := fun q => omega_raw q / Z_norm in
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
    let K_L := gram_from_Phi N inv_N Phi in
    let K_R := gram_from_Phi N inv_N Psi in
    (forall q, 0 < omega_raw q /\ omega_raw q <= 1) /\
    (0 < Z_norm /\ sumN Q w_R_q = 1) /\
    (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) /\
    (frob_inner N P1 P2 =
      sumN S_cnt (fun s1 =>
        sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 =>
            sumN S_cnt (fun t2 =>
              K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0231_ngq_step01_markov_trace_fgf)
    (conj (@v0231_ngq_step02_dirac_and_kesten_step)
    (conj (@v0231_ngq_step03_fourier_trace_split)
    (conj (@v0231_ngq_step04_trace_36_term_expansion)
    (conj (@v0231_ngq_step05_trace_Q_parameters)
    (conj (@v0231_ngq_step06_weighted_macro_split)
    (conj (@v0231_ngq_step07_kernel_span_projection)
    (conj (@v0231_ngq_step08_functional_measure_pushforward)
    (conj (@v0231_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0231_ngq_step10_frechet_covariance_evolution)
    (@v0231_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
