From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0125Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0125_ngq_step01_markov_trace_fgf.
Check @v0125_ngq_step02_dirac_and_kesten_step.
Check @v0125_ngq_step03_fourier_trace_split.
Check @v0125_ngq_step04_trace_36_term_expansion.
Check @v0125_ngq_step05_trace_Q_parameters.
Check @v0125_ngq_step06_weighted_macro_split.
Check @v0125_ngq_step07_kernel_span_projection.
Check @v0125_ngq_step08_functional_measure_pushforward.
Check @v0125_ngq_step09_compact_measure_pole_elimination.
Check @v0125_ngq_step10_frechet_covariance_evolution.
Check @v0125_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0125_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (eps : R) (p_cur : Vec)
         (P_pi P_mu0 : nat -> nat -> R)
         (m_pi m_mu0 sig_pi sig_mu0 a_val : R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    (((forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1) /\
     (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a_val - m_pi) (a_val - m_mu0) in
      let pi_val := gauss_pdf m_pi sig_pi a_val in
      let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a_val in
      let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a_val in
      (rho_val = rho_mix_rational eps L_ratio) /\
      (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
      (1 / (1 - (1 / 4)) = 4 / 3) /\
      (mu_val * rho_val = pi_val /\
       mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val)))) /\
  (forall (G : nat -> nat -> R) (t1 t2 : nat)
         (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R),
    dirac_eval (G t1) (fun h : nat -> R => h t2) = G t1 t2 /\
    (let F_next := i_t + gamma * rho * F in
     let c_next_i := c_i + u_i + v_i * F in
     let c_next_j := c_j + u_j + v_j * F in
     (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)) /\
     (c_next_i * F_next =
        (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * (F ^ 2)) /\
     (c_next_i * c_next_j =
        (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * (F ^ 2)) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon)))) /\
  (forall (N M B : nat) (ii gamma b_mu eta_w eta_pi sig_pi2 sN sM : R)
         (Fhat Fcur Fnext inext rho Delta Dhat reward That tau fstar Ract : nat -> R)
         (phi phiP psi : nat -> Vec)
         (Pcur Pnext Phat : Param3)
         (HsN : sN <> 0) (HsM : sM <> 0)
         (HB_nz : INR B <> 0) (Hsig_nz : sig_pi2 <> 0),
    sumN B (fun b =>
      step03_full_b N M B ii gamma b_mu eta_w eta_pi sig_pi2 sN sM
        Fhat Fcur Fnext inext rho Delta Dhat reward That tau fstar Ract
        phi phiP psi Pcur Phat b)
    + step03_global N M ii Pcur Pnext Phat
    =
    (sumN B (fun b =>
       step03_kin_b ii gamma b_mu
         Fhat Fcur Fnext inext rho Delta Dhat reward That tau b)
     + step03_global N M ii Pcur Pnext Phat)
    + sumN B (fun b =>
       step03_feat_b N M B ii gamma eta_w eta_pi sig_pi2 sN sM
         Dhat That Fcur rho Delta fstar Ract
         phi phiP psi Pcur Phat b)) /\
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
  (forall (B : nat) (invB2 : R) (K : nat -> nat -> R) (kc ka : nat -> R),
    (forall b b', (b < B)%nat -> (b' < B)%nat -> K b b' = K b' b) ->
    step05_Qww B invB2 K kc = step05_Qww_grouped B invB2 K kc /\
    step05_Qpp B invB2 K ka = step05_Qpp_grouped B invB2 K ka /\
    step05_Qwp B invB2 K kc ka = step05_Qwp_grouped B invB2 K kc ka /\
    step05_Qwp B invB2 K kc ka = step05_Qpw B invB2 K kc ka) /\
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
    sumN B (fun b =>
      S_traj_single_exponent
        (kw / sqrt (INR B))
        (kpi / sqrt (INR B))
        (kmu / sqrt (INR B))
        (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB
        (kw / sqrt (INR B)) (Fw b) (yD b)
        inv_sN gamma
        (kpi / sqrt (INR B)) (Fpi b)
        (kmu / sqrt (INR B)) (Fmu b)
        (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N B : nat) (inv_sN sc_w sc_pi : R)
    (Phi Psi : Mat) (w th_pi c_w c_pi : Vec),
    (forall j, (j < N)%nat ->
       sumN B (fun b => Phi b j * c_w b) = sc_w * w j) ->
    (forall j, (j < N)%nat ->
       sumN B (fun b => Psi b j * c_pi b) = sc_pi * th_pi j) ->
    inv_sN * inv_sN * sc_w = inv_sN ->
    inv_sN * inv_sN * sc_pi = inv_sN ->
    (forall b, (b < B)%nat ->
       sumN B
         (fun b' => gram_from_Phi N (inv_sN * inv_sN) Phi b b' * c_w b')
       = inv_sN * sumN N (fun j => Phi b j * w j))
    /\
    (forall b, (b < B)%nat ->
       sumN B
         (fun b' => gram_from_Phi N (inv_sN * inv_sN) Psi b b' * c_pi b')
       = inv_sN * sumN N (fun j => Psi b j * th_pi j))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Q S_cnt : nat)
         (wq : Vec)
         (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec)
         (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    (
      (
        - (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
          (Hdd * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) ^ 2 +
           2 * Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) *
             ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
           Htt * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) ^ 2)) -
        (1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
        - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
      ) /\
      (
        Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Hdt * (yD * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
               ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
        Htt * ytau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        yD * uD + ytau * utau
      ) /\
      (
        - (1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
        - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
      )
    ) /\
    (
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i) /\
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k))
    )) /\
  (forall (eps m_pi m_mu0 sig_pi sig_mu0 a Lval : R)
         (Q : nat) (wq rho : nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    0 < Lval ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q (fun q => wq q * rho q) = 1 ->
    (forall q, (q < Q)%nat -> rho q ^ 2 <= rho q / (1 - eps)) ->
    (1 / (1 - eps) - Lval / ((1 - eps) * Lval + eps) =
       eps / ((1 - eps) * ((1 - eps) * Lval + eps)))
    /\ (0 < eps / ((1 - eps) * ((1 - eps) * Lval + eps)))
    /\ (0 < Lval / ((1 - eps) * Lval + eps) /\
        Lval / ((1 - eps) * Lval + eps) <= 1 / (1 - eps))
    /\ (1 / (1 - (1 / 4)) = 4 / 3)
    /\ (forall B : nat,
          (1 / (1 - (1 / 4))) ^ (2 * B) = (4 / 3) ^ (2 * B))
    /\ (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
        rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps))
    /\ (sumN Q (fun q => wq q * rho q ^ 2) <= 1 / (1 - eps))) /\
  (forall (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat),
    let z_bar := fun r => sumN Q (fun q => wq q * z q r) in
  let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
  let Sig_zz := fun r s =>
    sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
  let C_ng := fun r s =>
    sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
  let Sig_dd := fun r s =>
    sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
  let M_next := fun r s =>
    Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
  (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
  (sumN Q (fun q =>
     wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
            ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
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
  exact (conj (@v0125_ngq_step01_markov_trace_fgf)
    (conj (@v0125_ngq_step02_dirac_and_kesten_step)
    (conj (@v0125_ngq_step03_fourier_trace_split)
    (conj (@v0125_ngq_step04_trace_36_term_expansion)
    (conj (@v0125_ngq_step05_trace_Q_parameters)
    (conj (@v0125_ngq_step06_weighted_macro_split)
    (conj (@v0125_ngq_step07_kernel_span_projection)
    (conj (@v0125_ngq_step08_functional_measure_pushforward)
    (conj (@v0125_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0125_ngq_step10_frechet_covariance_evolution)
    (@v0125_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
