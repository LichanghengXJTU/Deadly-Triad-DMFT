From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0107Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0107_step01_fgf_and_rho_identity.
Check @v0107_step02_dirac_embedding_and_td_decomp.
Check @v0107_step03_multi_iteration_fourier_split.
Check @v0107_step04_gaussian_bilinear_expansion.
Check @v0107_step05_grouped_order_parameters.
Check @v0107_step06_macro_action_three_part_split.
Check @v0107_step07_causal_saddle_reduction.
Check @v0107_step08_dual_hst_and_langevin_grouping.
Check @v0107_step09_tilted_gaussian_and_wick_moments.
Check @v0107_step10_closed_macro_evolution_and_symmetry.

Theorem v0107_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4)
         (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (S_cnt : nat) (p_cur : nat -> R)
         (P_pi P_mu0 : nat -> nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    (forall s : nat,
        (s < S_cnt)%nat ->
        sumN S_cnt (fun sp : nat => P_pi s sp) = 1) ->
    (forall s : nat,
        (s < S_cnt)%nat ->
        sumN S_cnt (fun sp : nat => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let pi_val := gauss_pdf m_pi sig_pi a in
     let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
     (rho_val = rho_mix_rational eps L_ratio) /\
     (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
     (1 / (1 - (1 / 4)) = 4 / 3) /\
     (mu_val * rho_val = pi_val /\
      mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val)) /\
    ((forall s : nat,
        (s < S_cnt)%nat ->
        sumN S_cnt (fun sp : nat => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\
     sumN S_cnt
       (fun sp : nat =>
          sumN S_cnt
            (fun s : nat => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1)) /\
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma Bbatch sig_pi eta_w eta_pi eta_f rho kc ka Delta R_act
          i_term f_s f_sp phi_val psi_val psi_prime_val : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (sqrt Bbatch * (eta_w / (Bbatch * sqrt (INR N))) =
       eta_w / (sqrt Bbatch * sqrt (INR N))) /\
    ((eta_w / (Bbatch * sqrt (INR N))) * (rho * kc * Delta * phi_val) =
       eta_w * rho * kc * Delta * phi_val / (Bbatch * sqrt (INR N))) /\
    ((eta_pi / (Bbatch * sqrt (INR M))) *
         (rho * ka * Delta * R_act * psi_val / sig_pi ^ 2) =
       eta_pi * rho * ka * Delta * R_act * psi_val /
         (Bbatch * sqrt (INR M) * sig_pi ^ 2)) /\
    ((eta_f / (Bbatch * sqrt (INR M))) *
         ((i_term + gamma * rho * f_s - f_sp) * psi_prime_val) =
       eta_f * (i_term + gamma * rho * f_s - f_sp) * psi_prime_val /
         (Bbatch * sqrt (INR M)))) /\
  (forall (L N M D4 B : nat)
         (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param4)
         (aux_path : nat -> AuxFieldsB)
         (F4_path fl4_path fhat4_path : nat -> nat -> R)
         (s_of s_next_of s4_of : nat -> nat -> nat),
    sumN L
      (fun n =>
         S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4
           cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R
           (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
           (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n)
           (s_of n) (s_next_of n) (s4_of n)) =
    sumN L
      (fun n =>
         S_kin_4sec_step N M D4 B b_mu b_aux4
           (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
           (aux_path n) (fl4_path n) (fhat4_path n)) +
    sumN L
      (fun n =>
         S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
           (phi n) (psi n) (feat4 n) w_R
           (X_path n) (Xhat_path n) (aux_path n) (F4_path n)
           (fhat4_path n) (s_of n) (s_next_of n) (s4_of n))) /\
  (forall (D Kdim : nat) (L_mat : Mat) (q : Vec) (K : Mat) (p : Param4),
    (forall i j, K i j = K j i) ->
    (- (1 / 2) * sumN Kdim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D Kdim L_mat) q)
    /\ (dot 4%nat (Step04_j4 p)
          (fun i => sumN 4%nat (fun j => K i j * Step04_j4 p j))
        = Step04_double_sum K p)
    /\ (- (1 / 2) * Step04_double_sum K p
        = - (1 / 2) * Step04_explicit_sym_quad K p)) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat)
    (qww qwp qpp kc ka Gw Gpi : nat -> R)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma_eta : R),
    sig_pi2 <> 0 ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
       = step05_eq11_rhs N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)
    /\
    (sumN B (fun b =>
        qww b * (kc b * Gw b) ^ 2
        + 2 * qwp b * (kc b * Gw b) * (ka b * Gpi b)
        + qpp b * (ka b * Gpi b) ^ 2)
       = sumN B (fun b =>
        qww b * (kc b) ^ 2 * (Gw b) ^ 2
        + 2 * qwp b * kc b * ka b * (Gw b) * (Gpi b)
        + qpp b * (ka b) ^ 2 * (Gpi b) ^ 2))
    /\
    (let eps_f := (i_sp - f_sp) + gamma_eta * rho * f_s in
     let h_w := eta_w * kc_v * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
     let h_eta := eta_f * eps_f in
     h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma_eta * rho * f_s * (i_sp - f_sp) + (gamma_eta ^ 2) * (rho ^ 2) * (f_s ^ 2)) /\
     h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma_eta * kc_v * (rho ^ 2) * delta * f_s) /\
     h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma_eta * ka_v * (rho ^ 2) * delta * R_act * f_s))) /\
  (forall (N M B : nat)
  (KB : KernelBlocks)
  (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec)
  (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : nat -> R)
  (OP : CollectiveOP)
  (L : ConjugateOP),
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
  (forall (Sdim N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param4)
    (Phi Psi : Mat) (cwv cpiv cetav : Vec),
    (forall s, (s < Sdim)%nat ->
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cwv t)))
      = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cwv t))
    /\
    (forall s, (s < Sdim)%nat ->
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cpiv t)))
      = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpiv t))
    /\
    (forall s, (s < Sdim)%nat ->
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cetav t)))
      = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cetav t))
    /\
    S_traj_single_exponent cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R) (N M D4 : nat)
         (Xn Xnext Xhat Drift xi_step : Param4),
  (let detH := Hdd * Htt - Hdt ^ 2 in
   detH <> 0 ->
   let aD := (Htt * uD - Hdt * utau) / detH in
   let atau := (- Hdt * uD + Hdd * utau) / detH in
   (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                  (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
    - (1 / 2) * (uD * aD + utau * atau) =
    - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
   (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
    yD * uD + ytau * utau) /\
   (- (1 / 2) * (uD * aD + utau * atau) =
    - (1 / (2 * detH)) *
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) /\
  (dot4 N M D4 Xhat
     {| p4_w := fun j => p4_w Xnext j - p4_w Xn j;
        p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
        p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j;
        p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
   - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
   dot4 N M D4 Xhat
     {| p4_w := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
        p4_pi := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
        p4_mu := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
        p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |})) /\
  (forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R) (Omega : Type)
         (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let pi_val := gauss_pdf m_pi sig_pi a in
     let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
     (rho_val = rho_mix_rational eps L_ratio) /\
     (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
     (1 / (1 - (1 / 4)) = 4 / 3) /\
     (mu_val * rho_val = pi_val /\ mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val)) /\
    (let E := BSN_E Omega B2 in
     let Z1 := BSN_Z1 Omega B2 in
     let Z2 := BSN_Z2 Omega B2 in
     let tau := fun w => mtau + s_t * Z1 w in
     let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
     let v_tau := s_t ^ 2 in
     let c_Dt := a_d * s_t in
     let v_D := a_d ^ 2 + b_d ^ 2 in
     E_val Omega E Delta = mD /\
     E_val Omega E tau = mtau /\
     E_val Omega E (fun w => Delta w * tau w) = mD * mtau + c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
     E_val Omega E (fun w => (Delta w) ^ 2 * tau w) =
       (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2 * (tau w) ^ 2) =
       (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) /\
  (forall (D B S_cnt N : nat) (inv_N : R)
         (P A Q1 A_dyn Sigma_step Phi M1 M2 : Mat)
         (bbar c_start : Vec)
         (p0 p1 : Vec)
         (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat)
         (h_step : nat -> Vec)
         (i k j : nat),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (
      (P i k + mat_mul D P (mat_trans A) i k +
         mat_trans (mat_mul D P (mat_trans A)) i k +
         (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k) +
         ((INR B - 1) / INR B) * mat_mul D (mat_mul D A P) (mat_trans A) i k =
       mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k +
         (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k -
                         mat_mul D (mat_mul D A P) (mat_trans A) i k))
      /\
      (B = 1%nat ->
       mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k +
         (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k -
                         mat_mul D (mat_mul D A P) (mat_trans A) i k) =
       P i k + mat_mul D P (mat_trans A) i k +
         mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k)
    )
    /\
    (mat_trans (mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step) i k =
     mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step i k)
    /\
    (frob_inner N (span_cov S_cnt N inv_N Phi M1) (span_cov S_cnt N inv_N Phi M2) =
     sumN S_cnt
       (fun s1 => sumN S_cnt
         (fun s2 => sumN S_cnt
           (fun t1 => sumN S_cnt
             (fun t2 => gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2 *
                         gram_from_Phi N inv_N Phi s2 t2 * M2 t1 t2)))))
    /\
    (sumN S_cnt
       (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) +
                 p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
     (fun r => sumN S_cnt (fun s0 => p0 s0 * mu0 s0 r + p1 s0 * mu1 s0 r)) i *
     (fun r => sumN S_cnt (fun s0 => p0 s0 * mu0 s0 r + p1 s0 * mu1 s0 r)) k =
     sumN S_cnt
       (fun s =>
         p0 s * (W0 s i k +
                 (mu0 s i - (fun r => sumN S_cnt (fun s0 => p0 s0 * mu0 s0 r + p1 s0 * mu1 s0 r)) i) *
                 (mu0 s k - (fun r => sumN S_cnt (fun s0 => p0 s0 * mu0 s0 r + p1 s0 * mu1 s0 r)) k)) +
         p1 s * (W1 s i k +
                 (mu1 s i - (fun r => sumN S_cnt (fun s0 => p0 s0 * mu0 s0 r + p1 s0 * mu1 s0 r)) i) *
                 (mu1 s k - (fun r => sumN S_cnt (fun s0 => p0 s0 * mu0 s0 r + p1 s0 * mu1 s0 r)) k))))
    /\
    ((c_start i + acc_prefix B h_step i) * (c_start j + acc_prefix B h_step j) =
     c_start i * c_start j + c_start i * acc_prefix B h_step j +
     acc_prefix B h_step i * c_start j +
     sumN B (fun t => acc_prefix t h_step i * h_step t j +
                      h_step t i * acc_prefix t h_step j +
                      h_step t i * h_step t j))).
Proof.
  exact (conj (@v0107_step01_fgf_and_rho_identity)
    (conj (@v0107_step02_dirac_embedding_and_td_decomp)
    (conj (@v0107_step03_multi_iteration_fourier_split)
    (conj (@v0107_step04_gaussian_bilinear_expansion)
    (conj (@v0107_step05_grouped_order_parameters)
    (conj (@v0107_step06_macro_action_three_part_split)
    (conj (@v0107_step07_causal_saddle_reduction)
    (conj (@v0107_step08_dual_hst_and_langevin_grouping)
    (conj (@v0107_step09_tilted_gaussian_and_wick_moments)
    (@v0107_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
