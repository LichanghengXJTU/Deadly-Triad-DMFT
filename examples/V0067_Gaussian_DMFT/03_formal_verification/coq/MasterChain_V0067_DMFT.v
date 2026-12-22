From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0067Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0067_step01_fgf_and_rho_identity.
Check @v0067_step02_dirac_embedding_and_td_decomp.
Check @v0067_step03_multi_iteration_fourier_split.
Check @v0067_step04_gaussian_bilinear_expansion.
Check @v0067_step05_grouped_order_parameters.
Check @v0067_step06_macro_action_three_part_split.
Check @v0067_step07_causal_saddle_reduction.
Check @v0067_step08_dual_hst_and_langevin_grouping.
Check @v0067_step09_tilted_gaussian_and_wick_moments.
Check @v0067_step10_closed_macro_evolution_and_symmetry.

Theorem v0067_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
         (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (S_cnt : nat) (eps_k : R) (p_cur : nat -> R)
         (P_pi P_mu0 : nat -> nat -> R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    0 < eps_k -> eps_k < 1 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    ((let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
      let pi_val := gauss_pdf m_pi sig_pi a in
      let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
      let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
      (rho_val = rho_mix_rational eps L_ratio) /\
      (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
      (1 / (1 - (1 / 4)) = 4 / 3) /\
      (mu_val * rho_val = pi_val /\
       mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val)) /\
     ((forall s, (s < S_cnt)%nat ->
        sumN S_cnt (fun sp => P_mix_kernel eps_k P_pi P_mu0 s sp) = 1) /\
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps_k P_pi P_mu0 s sp)) = 1))) /\
  (forall (N M B : nat)
         (gamma eta_w eta_pi eta_mu sig_pi rho Delta R_act phi_s psi_s
          k_c k_a k_w c_w c_pi c_mu : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    eta_mu = 0 ->
    c_w = eta_w / (INR B * sqrt (INR N)) ->
    c_pi = eta_pi / (INR B * sqrt (INR M)) ->
    c_mu = eta_mu / (INR B * sqrt (INR M)) ->
    k_c = 1%R ->
    k_a = 1%R ->
    k_w = sqrt (INR B) * c_w ->
    (dirac_eval 0%nat (fun n : nat => dirac_eval (S n) (fun m : nat => G n m)) = G 0%nat 1%nat) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (c_mu = 0) /\
    (k_c * c_w * rho * Delta * phi_s =
       k_c * eta_w * rho * Delta * phi_s / (INR B * sqrt (INR N))) /\
    (k_a * c_pi * force_pi sig_pi rho 1%R R_act * psi_s =
       k_a * eta_pi * rho * R_act * psi_s /
         (INR B * sqrt (INR M) * sig_pi ^ 2)) /\
    (k_c * ((k_w / sqrt (INR B)) * rho * Delta * phi_s) =
       k_c * eta_w * rho * Delta * phi_s / (INR B * sqrt (INR N)))) /\
  (forall (L N M B : nat) (gamma b_mu cw cpi cmu : R) (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param3) (aux_path : nat -> AuxFieldsB) (s_of s_next_of : nat -> nat -> nat),
    sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)) =
    sumN L (fun n => S_kin_src_aux_step N M B b_mu (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) /\
  ((forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
      - (1 / 2) * sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
  /\
  (forall (Kmat : Mat) (J : Vec),
      - (1 / 2) * dot 3%nat J (fun i : nat => sumN 3%nat (fun j : nat => Kmat i j * J j))
      = - (1 / 2) *
        (J 0%nat * (Kmat 0%nat 0%nat * J 0%nat) +
         J 0%nat * (Kmat 0%nat 1%nat * J 1%nat) +
         J 0%nat * (Kmat 0%nat 2%nat * J 2%nat) +
         J 1%nat * (Kmat 1%nat 0%nat * J 0%nat) +
         J 1%nat * (Kmat 1%nat 1%nat * J 1%nat) +
         J 1%nat * (Kmat 1%nat 2%nat * J 2%nat) +
         J 2%nat * (Kmat 2%nat 0%nat * J 0%nat) +
         J 2%nat * (Kmat 2%nat 1%nat * J 1%nat) +
         J 2%nat * (Kmat 2%nat 2%nat * J 2%nat)))) /\
  (forall (B : nat) (Kww Kwp Kwm Kpp Kpm Kmm : R)
         (kc ka km : R) (Gw Gp Gm hD ht : Vec),
    (0 < B)%nat ->
    step05_S_compact B Kww Kwp Kwm Kpp Kpm Kmm Gw Gp Gm hD ht
    = step05_S_grouped B Kww Kwp Kwm Kpp Kpm Kmm Gw Gp Gm hD ht
    /\
    step05_Q B (fun b => kc * Gw b) (fun b => kc * Gw b)
      = (kc * kc) * step05_Q B Gw Gw
    /\
    step05_Q B (fun b => kc * Gw b) (fun b => ka * Gp b)
      = (kc * ka) * step05_Q B Gw Gp
    /\
    step05_Q B (fun b => kc * Gw b) (fun b => km * Gm b)
      = (kc * km) * step05_Q B Gw Gm
    /\
    step05_Q B (fun b => ka * Gp b) (fun b => ka * Gp b)
      = (ka * ka) * step05_Q B Gp Gp
    /\
    step05_Q B (fun b => ka * Gp b) (fun b => km * Gm b)
      = (ka * km) * step05_Q B Gp Gm
    /\
    step05_Q B (fun b => km * Gm b) (fun b => km * Gm b)
      = (km * km) * step05_Q B Gm Gm) /\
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
  sumN B
    (fun b =>
       S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma
         cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M : nat) (inv_sN inv_sM : R) (Phi Psi : Mat)
         (cw cpi : Vec) (Smacro dSm : R)
         (O L dO dL : Param3),
    Smacro = 0 ->
    (forall i : nat, (i < N)%nat -> p_w L i = 0) ->
    (forall i : nat, (i < N)%nat -> p_pi O i = 0) ->
    (forall i : nat, (i < N)%nat -> p_mu L i = 0) ->
    (dSm + step07_inner3 N dO L = 0) ->
    (step07_inner3 N O dL = 0) ->
    dSm = 0 ->
    (dSm + step07_inner3 N dO L = 0) /\
    (step07_inner3 N O dL = 0) /\
    (((dSm + step07_inner3 N dO L) +
        (- step07_inner3 N dO L - dSm) + dSm) = 0) /\
    (step07_S_collective_pair N Smacro O L = 0) /\
    (forall i : nat,
       step07_fapply N inv_sN Phi (step07_ftrans N inv_sN Phi cw) i =
       sumN N (fun k : nat =>
         step07_gram N (inv_sN * inv_sN) Phi i k * cw k)) /\
    (forall i : nat,
       step07_fapply M inv_sM Psi (step07_ftrans M inv_sM Psi cpi) i =
       sumN M (fun k : nat =>
         step07_gram M (inv_sM * inv_sM) Psi i k * cpi k))) /\
  (forall (Hdd Hdt Htt uD utau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    forall (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3),
      (dot 2 (step08_vec2 uD utau)
          (fun i => sumN 2 (fun j =>
              step08_cinv2 Hdd Hdt Htt i j * step08_vec2 uD utau j))
       = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
         / (Hdd * Htt - Hdt ^ 2))
      /\
      (dot3 N M Xhat
          (mkParam3
            (fun i => p_w Xnext i - (p_w Xn i + p_w Drift i + p_w xi_step i))
            (fun i => p_pi Xnext i - (p_pi Xn i + p_pi Drift i + p_pi xi_step i))
            (fun i => p_mu Xnext i - (p_mu Xn i + p_mu Drift i + p_mu xi_step i)))
       = dot3 N M Xhat Xnext - dot3 N M Xhat Xn
         - dot3 N M Xhat Drift - dot3 N M Xhat xi_step)) /\
  (forall (eps piVal mu0Val sig_pi sig_mu0 : R)
         (mD mtau Cdd Cdt Ctt : R)
         (Omega : Type) (B2 : BiStdNormal Omega),
    0 < eps -> eps < 1 ->
    0 < piVal -> 0 < mu0Val ->
    0 < sig_pi -> 0 < sig_mu0 ->
    ((1 - eps) * piVal + eps * mu0Val) *
      (piVal / ((1 - eps) * piVal + eps * mu0Val)) = piVal
    /\
    ((1 - eps) * piVal + eps * mu0Val) *
      (piVal / ((1 - eps) * piVal + eps * mu0Val)) ^ 2
      <= (1 / (1 - eps)) * piVal
    /\
    (1 / (1 - 1 / 4) = 4 / 3)
    /\
    (((mD ^ 2) * (mtau ^ 2) + mD ^ 2 * Ctt + Cdd * mtau ^ 2
       + sumN 3 (fun i : nat =>
           match i with
           | O => Cdd * Ctt
           | S O => Cdt * Cdt
           | S (S O) => Cdt * Cdt
           | _ => 0%R
           end)
       + 4 * mD * mtau * Cdt)
      =
      ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt)
       + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2))) /\
  (forall
    (D B30 : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat),
    (0 < B30)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s : nat, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    forall (A_dyn Sigma_step : Mat),
    (forall r s : nat, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    forall (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat),
    forall (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat),
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    forall (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (j : nat),
    (let B_r := INR B30 in
     let R_mat := mat_mul D P (mat_trans A) in
     let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
     let bbT := mat_outer bbar bbar in
     let I_p_A := mat_add mat_id A in
     let D_eff := fun r s : nat => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
     (B30 = 1%nat -> mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k))
    /\
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
     mat_trans P_next i k = P_next i k)
    /\
    (let cbar := fun r : nat => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
    /\
    (let C_B := acc_prefix B37 h_step in
     (c_start i + C_B i) * (c_start j + C_B j) =
     c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
     sumN B37 (fun k0 => acc_prefix k0 h_step i * h_step k0 j + h_step k0 i * acc_prefix k0 h_step j + h_step k0 i * h_step k0 j))
    /\
    (let P1 := span_cov S_cnt N inv_N Phi M1 in
     let P2 := span_cov S_cnt N inv_N Phi M2 in
     let K := gram_from_Phi N inv_N Phi in
     frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0067_step01_fgf_and_rho_identity)
    (conj (@v0067_step02_dirac_embedding_and_td_decomp)
    (conj (@v0067_step03_multi_iteration_fourier_split)
    (conj (@v0067_step04_gaussian_bilinear_expansion)
    (conj (@v0067_step05_grouped_order_parameters)
    (conj (@v0067_step06_macro_action_three_part_split)
    (conj (@v0067_step07_causal_saddle_reduction)
    (conj (@v0067_step08_dual_hst_and_langevin_grouping)
    (conj (@v0067_step09_tilted_gaussian_and_wick_moments)
    (@v0067_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
