From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0218Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0218_ngq_step01_markov_trace_fgf.
Check @v0218_ngq_step02_dirac_and_kesten_step.
Check @v0218_ngq_step03_fourier_trace_split.
Check @v0218_ngq_step04_trace_36_term_expansion.
Check @v0218_ngq_step05_trace_Q_parameters.
Check @v0218_ngq_step06_weighted_macro_split.
Check @v0218_ngq_step07_kernel_span_projection.
Check @v0218_ngq_step08_functional_measure_pushforward.
Check @v0218_ngq_step09_compact_measure_pole_elimination.
Check @v0218_ngq_step10_frechet_covariance_evolution.
Check @v0218_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0218_complete_dmft_derivation_certified :
  (forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur) /\
    (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
       (X_traj : Omega -> nat -> Param3),
       FGF_Z E L N M X_traj zero_sources = mkC 1 0)) /\
  (forall (rho Delta Ract sig_pi2 Ftr Fcur inext gamma : R),
    sig_pi2 <> 0 ->
    (rho * Delta + sig_pi2 * (Ftr * (rho * Delta * Ract / sig_pi2)) =
     rho * Delta + Ftr * rho * Delta * Ract) /\
    ((inext + gamma * rho * Fcur) ^ 2 =
     inext ^ 2 + 2 * gamma * inext * rho * Fcur + gamma ^ 2 * rho ^ 2 * Fcur ^ 2)) /\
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
    (forall i j,
      (i < N)%nat -> (j < N)%nat ->
      mat_pp KB i j = mat_pp KB j i) ->
  (forall i j,
      (i < M)%nat -> (j < M)%nat ->
      mat_ss KB i j = mat_ss KB j i) ->
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B : nat) (kc ka sigpi : R)
         (rho Delta F Ract : nat -> R),
    0 < INR B ->
    0 < sigpi ->
    (sumN B (fun b : nat =>
       (1 / INR B) * (kc * rho b * Delta b) ^ 2)
     = sumN B (fun b : nat =>
       (kc ^ 2 / INR B) * rho b ^ 2 * Delta b ^ 2))
    /\
    (sumN B (fun b : nat =>
       (1 / INR B) *
          (ka * F b * rho b * Delta b * Ract b / sigpi ^ 2) ^ 2)
     = sumN B (fun b : nat =>
       (ka ^ 2 / INR B) * F b ^ 2 * rho b ^ 2 * Delta b ^ 2 *
          Ract b ^ 2 / sigpi ^ 4))
    /\
    (sumN B (fun b : nat =>
       (1 / INR B) * (kc * rho b * Delta b) *
          (ka * F b * rho b * Delta b * Ract b / sigpi ^ 2))
     = sumN B (fun b : nat =>
       (kc * ka / INR B) * F b * rho b ^ 2 * Delta b ^ 2 *
          Ract b / sigpi ^ 2))) /\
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
  sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M Sdim : nat) (inv_sN inv_sM : R)
         (Phi Psi : Mat) (c_w c_pi c_mu : Vec),
    (forall i : nat,
       sumN N
         (fun k : nat =>
            (inv_sN * Phi i k) *
            sumN Sdim (fun j : nat => (inv_sN * Phi j k) * c_w j))
       =
       sumN Sdim
         (fun j : nat =>
            gram_from_Phi N (inv_sN * inv_sN) Phi i j * c_w j))
    /\
    (forall i : nat,
       sumN M
         (fun k : nat =>
            (inv_sM * Psi i k) *
            sumN Sdim (fun j : nat => (inv_sM * Psi j k) * c_pi j))
       =
       sumN Sdim
         (fun j : nat =>
            gram_from_Phi M (inv_sM * inv_sM) Psi i j * c_pi j))
    /\
    (forall i : nat,
       sumN M
         (fun k : nat =>
            (inv_sM * Psi i k) *
            sumN Sdim (fun j : nat => (inv_sM * Psi j k) * c_mu j))
       =
       sumN Sdim
         (fun j : nat =>
            gram_from_Phi M (inv_sM * inv_sM) Psi i j * c_mu j))) /\
  (forall (Q S_cnt : nat) (Hdd Hdt Htt uD utau yD ytau : R)
         (wq : Vec) (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec) (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat ->
       sumN S_cnt (fun s => ind_state q s) = 1) ->
    (let detH := Hdd * Htt - Hdt ^ 2 in
     let aD := (Htt * uD - Hdt * utau) / detH in
     let atau := (- Hdt * uD + Hdd * utau) / detH in
     (- (1 / 2) *
        ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
         (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
        - (1 / 2) * (uD * aD + utau * atau) =
      - (1 / 2) *
        (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) /\
     (- (1 / 2) * (uD * aD + utau * atau) =
      - (1 / (2 * detH)) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
    /\
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
     sumN S_cnt
       (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
     sumN Q (fun q => wq q * z_next q i) /\
     sumN S_cnt
       (fun s => sumN Q (fun q => wq q * ind_state q s *
                         (z_next q i * z_next q k))) =
     sumN Q (fun q => wq q * (z_next q i * z_next q k)))) /\
  (forall (Q : nat) (wq xi tau : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    0 <= Btau ->
    (forall q : nat, (q < Q)%nat ->
       (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2 =
       - (9 / 32) * (xi q + (25 / 9) * tau q)^2
         + (25 / 18) * (tau q)^2)
    /\
    (forall q : nat, (q < Q)%nat ->
       ln (5 / 4) + (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2
       <= ln (5 / 4) + (25 / 18) * Btau^2)
    /\
    sumN Q (fun q : nat => wq q *
       exp (ln (5 / 4) + (xi q)^2 / 2 - (25 / 32) * (xi q + tau q)^2))
       <= (5 / 4) * exp ((25 / 18) * Btau^2)) /\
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
         (F_star c_star inv_N : R) (Phi Psi M1 M2 : Mat),
  (2 <= Q)%nat ->
  let omega_raw := fun q : nat =>
      quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
  let Z_norm := sumN Q omega_raw in
  let w_R_q := fun q : nat => omega_raw q / Z_norm in
  let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
  let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
  let K_L := gram_from_Phi N inv_N Phi in
  let K_R := gram_from_Phi N inv_N Psi in
  (forall q : nat, 0 < omega_raw q /\ omega_raw q <= 1) /\
  (0 < Z_norm /\ sumN Q w_R_q = 1) /\
  (0 < 1 - sumN Q (fun q : nat => (w_R_q q) ^ 2)) /\
  frob_inner N P1 P2 =
    sumN S_cnt (fun s1 =>
      sumN S_cnt (fun s2 =>
        sumN S_cnt (fun t1 =>
          sumN S_cnt (fun t2 =>
            K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))).
Proof.
  exact (conj (@v0218_ngq_step01_markov_trace_fgf)
    (conj (@v0218_ngq_step02_dirac_and_kesten_step)
    (conj (@v0218_ngq_step03_fourier_trace_split)
    (conj (@v0218_ngq_step04_trace_36_term_expansion)
    (conj (@v0218_ngq_step05_trace_Q_parameters)
    (conj (@v0218_ngq_step06_weighted_macro_split)
    (conj (@v0218_ngq_step07_kernel_span_projection)
    (conj (@v0218_ngq_step08_functional_measure_pushforward)
    (conj (@v0218_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0218_ngq_step10_frechet_covariance_evolution)
    (@v0218_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
