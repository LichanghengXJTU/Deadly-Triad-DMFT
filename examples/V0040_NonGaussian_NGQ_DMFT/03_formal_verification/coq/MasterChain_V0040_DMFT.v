From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0040Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0040_ngq_step01_markov_trace_fgf.
Check @v0040_ngq_step02_dirac_and_kesten_step.
Check @v0040_ngq_step03_fourier_trace_split.
Check @v0040_ngq_step04_trace_36_term_expansion.
Check @v0040_ngq_step05_trace_Q_parameters.
Check @v0040_ngq_step06_weighted_macro_split.
Check @v0040_ngq_step07_kernel_span_projection.
Check @v0040_ngq_step08_functional_measure_pushforward.
Check @v0040_ngq_step09_compact_measure_pole_elimination.
Check @v0040_ngq_step10_frechet_covariance_evolution.
Check @v0040_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0040_complete_dmft_derivation_certified :
  (forall (S_cnt L N M D4 : nat)
         (p_cur : nat -> R)
         (P_mu : nat -> nat -> R)
         (Omega : Type)
         (E : NormExpectation Omega)
         (X_traj : Omega -> nat -> Param4),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur /\
    FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
  (forall (N B : nat) (w psi : Vec) (Fw : nat -> Vec) (c : R)
         (i_t gamma rho F_cur c_i c_j u_i u_j v_i v_j tau : R),
    (dot N (fun j => w j + c * sumN B (fun b => Fw b j)) psi
      = dot N w psi + c * sumN B (fun b => dot N (Fw b) psi))
    /\
    (let F_next := i_t + gamma * rho * F_cur in
     let c_next_i := c_i + u_i + v_i * F_cur in
     let c_next_j := c_j + u_j + v_j * F_cur in
     (F_next^2 = i_t^2 + 2 * gamma * i_t * rho * F_cur + (gamma^2) * (rho^2) * (F_cur^2)) /\
     (c_next_i * F_next = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F_cur + (v_i * gamma * rho) * (F_cur^2)) /\
     (c_next_i * c_next_j = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F_cur + (v_i * v_j) * (F_cur^2)) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon^2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau^2) / h_canon)))) /\
  (forall (L N M D4 B : nat)
         (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> nat -> Vec)
         (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param4)
         (aux_path : nat -> AuxFieldsB)
         (F4_path fl4_path fhat4_path : nat -> nat -> R)
         (s_of s_next_of s4_of : nat -> nat -> nat),
    sumN L (fun n =>
      S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)
        (F4_path n) (fl4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n))
    =
    sumN L (fun n =>
      S_kin_4sec_step N M D4 B b_mu b_aux4
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)
        (fl4_path n) (fhat4_path n))
    +
    sumN L (fun n =>
      S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (Xhat_path n) (aux_path n)
        (F4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n))) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B : nat) (kc ka kf : R)
         (Tw Tpi Teta fw fpi feta : nat -> R),
    (0 < B)%nat ->
    (forall b, (b < B)%nat -> Tw b = kc * fw b) ->
    (forall b, (b < B)%nat -> Tpi b = ka * fpi b) ->
    (forall b, (b < B)%nat -> Teta b = kf * feta b) ->
    sumN B (fun b =>
      Tw b * Tw b + Tpi b * Tpi b + Teta b * Teta b +
      Tw b * Tpi b + Tw b * Teta b + Tpi b * Teta b)
    =
    kc * kc * sumN B (fun b => fw b * fw b) +
    ka * ka * sumN B (fun b => fpi b * fpi b) +
    kf * kf * sumN B (fun b => feta b * feta b) +
    kc * ka * sumN B (fun b => fw b * fpi b) +
    kc * kf * sumN B (fun b => fw b * feta b) +
    ka * kf * sumN B (fun b => fpi b * feta b)) /\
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
    H_DD OP = h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X) ->
    H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
    H_tautau OP = h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X) ->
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
    sumN B (fun b =>
      S_traj_single_exponent cw cpi cmu (yD b) (ytau b)
        (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma
        cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N S_cnt : nat) (inv_N scale inv_sqrtN : R)
         (Phi : Mat) (w c : Vec),
    (forall a b : nat,
      gram_from_Phi N inv_N Phi a b =
      inv_N * sumN N (fun k : nat => Phi a k * Phi b k)) ->
    (forall k : nat, (k < N)%nat ->
      sumN S_cnt (fun j : nat => Phi j k * c j) = scale * w k) ->
    inv_N * scale = inv_sqrtN ->
    forall i : nat, (i < S_cnt)%nat ->
      inv_sqrtN * sumN N (fun k : nat => w k * Phi i k)
      = sumN S_cnt (fun j : nat =>
          gram_from_Phi N inv_N Phi i j * c j)) /\
  (forall (P : Param4) (Q S_cnt : nat)
         (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat)
         (Hdd Hdt Htt uD utau yD ytau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q (p4_w P) = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    let detH := Hdd * Htt - Hdt ^ 2 in
    let aD := (Htt * uD - Hdt * utau) / detH in
    let atau := (-Hdt * uD + Hdd * utau) / detH in
    (
      (- (1 / 2) *
          ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
           (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
       (1 / 2) * (uD * aD + utau * atau) =
       - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
      /\
      (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
       yD * uD + ytau * utau)
      /\
      (- (1 / 2) * (uD * aD + utau * atau) =
       - (1 / (2 * detH)) *
         (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
    ) /\
    (
      (sumN S_cnt (fun s => sumN Q (fun q => p4_w P q * ind_state q s)) = 1)
      /\
      (sumN S_cnt (fun s => sumN Q (fun q => p4_w P q * ind_state q s * z_next q i)) =
       sumN Q (fun q => p4_w P q * z_next q i))
      /\
      (sumN S_cnt (fun s => sumN Q (fun q => p4_w P q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => p4_w P q * (z_next q i * z_next q k)))
    )) /\
  (forall (Q : nat) (wq tau xi : nat -> R)
         (sig_mu sig_pi B_tau : R),
    0 < sig_mu ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= B_tau) ->
    (0 < sig_mu ^ 2 - sig_pi ^ 2) /\
    (forall q, (q < Q)%nat ->
       ln (sig_mu / sig_pi)
       - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
       + (xi q) ^ 2 / 2
       =
       ln (sig_mu / sig_pi)
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
       + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (forall (t x : R),
       (1 / 2) * x ^ 2 - (25 / 32) * (x + t) ^ 2
       = -(9 / 32) * (x + (25 / 9) * t) ^ 2 + (25 / 18) * t ^ 2) /\
    (forall q, (q < Q)%nat ->
       ln (sig_mu / sig_pi)
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2
       + (tau q) ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
       <= ln (sig_mu / sig_pi)
          + B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (forall q, (q < Q)%nat ->
       exp (ln (sig_mu / sig_pi)
            - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
            + (xi q) ^ 2 / 2)
       <= (sig_mu / sig_pi) *
          exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) /\
    sumN Q (fun q : nat =>
       wq q *
       exp (ln (sig_mu / sig_pi)
            - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)
            + (xi q) ^ 2 / 2))
    <= (sig_mu / sig_pi) *
       exp (B_tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))) /\
  (forall (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat),
    let z_bar := fun r => sumN Q (fun q => wq q * z q r) in
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
    let Sig_zz := fun r s =>
      sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
    let C_ng := fun r s =>
      sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
    let Sig_dd := fun r s =>
      sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
    (sumN Q (fun q =>
       wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
               ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
    (M_next k i = M_next i k)) /\
  (forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R)
         (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
    let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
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
  exact (conj (@v0040_ngq_step01_markov_trace_fgf)
    (conj (@v0040_ngq_step02_dirac_and_kesten_step)
    (conj (@v0040_ngq_step03_fourier_trace_split)
    (conj (@v0040_ngq_step04_trace_36_term_expansion)
    (conj (@v0040_ngq_step05_trace_Q_parameters)
    (conj (@v0040_ngq_step06_weighted_macro_split)
    (conj (@v0040_ngq_step07_kernel_span_projection)
    (conj (@v0040_ngq_step08_functional_measure_pushforward)
    (conj (@v0040_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0040_ngq_step10_frechet_covariance_evolution)
    (@v0040_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
