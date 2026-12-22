From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0058Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0058_ngq_step01_markov_trace_fgf.
Check @v0058_ngq_step02_dirac_and_kesten_step.
Check @v0058_ngq_step03_fourier_trace_split.
Check @v0058_ngq_step04_trace_36_term_expansion.
Check @v0058_ngq_step05_trace_Q_parameters.
Check @v0058_ngq_step06_weighted_macro_split.
Check @v0058_ngq_step07_kernel_span_projection.
Check @v0058_ngq_step08_functional_measure_pushforward.
Check @v0058_ngq_step09_compact_measure_pole_elimination.
Check @v0058_ngq_step10_frechet_covariance_evolution.
Check @v0058_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0058_complete_dmft_derivation_certified :
  (forall (S_cnt L N M : nat)
         (p_cur : nat -> R)
         (P_mu : nat -> nat -> R)
         (Omega : Type)
         (E : NormExpectation Omega)
         (X_traj : Omega -> nat -> Param3),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur
    /\ FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
  (forall (i_t gamma rho F theta_next w_next : R) (f : R -> R -> R),
    dirac_eval
      (fun w : R => dirac_eval (fun th : R => f w th) (fun g : R -> R => g theta_next))
      (fun g : R -> R => g w_next)
      = f w_next theta_next
    /\ (i_t + gamma * rho * F) ^ 2
       = i_t ^ 2 + 2 * gamma * i_t * rho * F
         + gamma ^ 2 * rho ^ 2 * F ^ 2) /\
  (forall (N M B : nat)
         (gamma b_mu eta_w eta_pi sig_pi : R)
         (Xnext X Xhat : Param3)
         (aux : Step03_BatchFields)
         (phi phip psi : nat -> Vec),
    Step03_total_expanded N M B gamma b_mu eta_w eta_pi sig_pi
      Xnext X Xhat aux phi phip psi =
      Step03_dyn N M Xhat Xnext X
      + sumN B (fun b : nat => Step03_kin_b gamma b_mu aux b)
      + sumN B
          (fun b : nat =>
             Step03_feature_b N M B gamma eta_w eta_pi sig_pi
               X Xhat aux phi phip psi b)
    /\ Step03_kin_total N M B gamma b_mu Xnext X Xhat aux =
      Step03_dyn N M Xhat Xnext X
      + sumN B (fun b : nat => Step03_kin_b gamma b_mu aux b)) /\
  (forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B : nat) (Ndim Mdim sig_pi eta_w eta_pi : R)
         (kc ka rho Delta Rfac : nat -> R)
         (HN : 0 < Ndim) (HM : 0 < Mdim)
         (Hsig : sig_pi <> 0) (HB : 0 < INR B),
  ( (1 / INR B) *
      sumN B (fun b => (eta_w / sqrt Ndim * kc b * rho b * Delta b) ^ 2)
    = eta_w ^ 2 / (INR B * Ndim) *
      sumN B (fun b => (kc b) ^ 2 * (rho b * Delta b) ^ 2) )
  /\
  ( (1 / INR B) *
      sumN B (fun b => (eta_pi / (sqrt Mdim * sig_pi ^ 2) * ka b * rho b * Delta b * Rfac b) ^ 2)
    = eta_pi ^ 2 / (INR B * Mdim * sig_pi ^ 4) *
      sumN B (fun b => (ka b) ^ 2 * (rho b * Delta b * Rfac b) ^ 2) )
  /\
  ( (1 / INR B) *
      sumN B (fun b =>
        (eta_w / sqrt Ndim * kc b * rho b * Delta b) *
        (eta_pi / (sqrt Mdim * sig_pi ^ 2) * ka b * rho b * Delta b * Rfac b))
    = eta_w * eta_pi / (INR B * sqrt Ndim * sqrt Mdim * sig_pi ^ 2) *
      sumN B (fun b => kc b * ka b * (rho b * Delta b) ^ 2 * Rfac b) )) /\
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
    H_Dtau OP =
      h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
        (p_w X) (p_pi X) (p_mu X) ->
    H_tautau OP =
      h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X) ->
    U_wD OP =
      r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
    U_wtau OP =
      r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
    U_piD OP =
      r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
    U_pitau OP =
      r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
    U_muD OP =
      r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
    U_mutau OP =
      r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
    B_r * Q_ww OP = sumN B (fun b => Fw b * Fw b) ->
    B_r * Q_pipi OP = sumN B (fun b => Fpi b * Fpi b) ->
    B_r * Q_mumu OP = sumN B (fun b => Fmu b * Fmu b) ->
    B_r * Q_wpi OP = sumN B (fun b => Fw b * Fpi b) ->
    B_r * Q_wmu OP = sumN B (fun b => Fw b * Fmu b) ->
    B_r * Q_pimu OP = sumN B (fun b => Fpi b * Fmu b) ->
    S_collective_pair B_r OP L +
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN B
      (fun b =>
         S_traj_single_exponent cw cpi cmu
           (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B
      (fun b =>
         S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma
           cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N B : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (a : nat),
    sumN N (fun j => (inv_sN * Phi a j) *
      (inv_sN * sumN B (fun b => Phi b j * c b)))
    = sumN B (fun b =>
        (gram_from_Phi N (inv_sN * inv_sN) Phi) a b * c b)) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Q S_cnt : nat)
         (wq : Vec)
         (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec)
         (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    (let detH := Hdd * Htt - Hdt ^ 2 in
     let aD := (Htt * uD - Hdt * utau) / detH in
     let atau := (- Hdt * uD + Hdd * utau) / detH in
     (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                    (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
       (1 / 2) * (uD * aD + utau * atau) =
       - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
       yD * uD + ytau * utau) /\
     (- (1 / 2) * (uD * aD + utau * atau) =
       - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) /\
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
       sumN Q (fun q => wq q * z_next q i) /\
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => wq q * (z_next q i * z_next q k)))) /\
  (forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall (sigpi sigmu t x : R),
        0 < sigpi ->
        sigpi < sigmu ->
        - (((t + sigmu * x) ^ 2) / (2 * sigpi ^ 2)) + (x ^ 2) / 2 =
        - (((sigmu ^ 2 - sigpi ^ 2) / (2 * sigpi ^ 2)) *
             (x + (sigmu / (sigmu ^ 2 - sigpi ^ 2)) * t) ^ 2)
        + (t ^ 2) / (2 * (sigmu ^ 2 - sigpi ^ 2)))
    /\
    (forall t x : R,
        - (((t + x) ^ 2) / (2 * (4 / 5) ^ 2)) + (x ^ 2) / 2 =
        - ((9 / 32) * (x + (25 / 9) * t) ^ 2)
        + (25 / 18) * t ^ 2)
    /\
    (forall q : nat, (q < Q)%nat ->
        - (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2)) + (xi q) ^ 2 / 2
        <= (25 / 18) * Btau ^ 2)
    /\
    sumN Q
      (fun q : nat =>
         wq q *
           ((5 / 4) *
              exp (- (((tau q + xi q) ^ 2) / (2 * (4 / 5) ^ 2))
                   + (xi q) ^ 2 / 2)))
    <= (5 / 4) * exp ((25 / 18) * Btau ^ 2)) /\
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
  exact (conj (@v0058_ngq_step01_markov_trace_fgf)
    (conj (@v0058_ngq_step02_dirac_and_kesten_step)
    (conj (@v0058_ngq_step03_fourier_trace_split)
    (conj (@v0058_ngq_step04_trace_36_term_expansion)
    (conj (@v0058_ngq_step05_trace_Q_parameters)
    (conj (@v0058_ngq_step06_weighted_macro_split)
    (conj (@v0058_ngq_step07_kernel_span_projection)
    (conj (@v0058_ngq_step08_functional_measure_pushforward)
    (conj (@v0058_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0058_ngq_step10_frechet_covariance_evolution)
    (@v0058_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
