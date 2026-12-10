(* ========================================================================= *)
(* V0032_Step01_06_Micro_Fourier_MacroAction.v                               *)
(* V0032 (J / TD / A / 32 | M, trace, unit):                      *)
(* Step-by-Step Formal Verification of DMFT Stages 1 through 6 (LHS = RHS).  *)
(* 0 Admitted, 0 Custom Axioms.                                              *)
(* ========================================================================= *)

From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Definition state_coord_128 (s : nat) : R :=
  -1 + (2 * INR s + 1) / 128.

Definition k_0_fixed (s : nat) : R :=
  1 + (1 / 2) * state_coord_128 s.

(* Continuing Markov Sampling M: Exact Marginal Mass Conservation & Sub-Markov Zero-Reward Survival *)
Theorem v0032_eq00_markov_marginal_mass_conservation
  (S_cnt : nat) (p_cur : Vec) (P_mu : nat -> nat -> R) :
  (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
  sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur.
Proof.
  intro Hrow.
  rewrite sumN_comm.
  apply sumN_ext; intros s Hs.
  rewrite (sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)), (Hrow s Hs); ring.
Qed.

(* Stage 1: V0032 Multiplier Evaluation, Importance Ratio, Force Factorization, and Frozen mu *)
Definition mult_kc_v0032 (s : nat) (fstar_tbl f_learned_tbl : Vec) (F_tr : R) : R :=
  F_tr.

Definition mult_ka_v0032 (s : nat) (fstar_tbl f_learned_tbl : Vec) (F_tr : R) : R :=
  1.

Definition force_w_v0032 (s : nat) (fstar_tbl f_learned_tbl : Vec) (F_tr rho Delta : R) : R :=
  mult_kc_v0032 s fstar_tbl f_learned_tbl F_tr * force_w rho Delta.

Definition force_pi_v0032 (s : nat) (fstar_tbl f_learned_tbl : Vec) (F_tr sig_pi rho Delta R_act : R) : R :=
  mult_ka_v0032 s fstar_tbl f_learned_tbl F_tr * force_pi sig_pi rho Delta R_act.

Theorem v0032_eq01_02_policy_gap_and_importance_ratio
  (m_pi m_mu sig_pi sig_mu xi : R) :
  0 < sig_pi -> 0 < sig_mu ->
  let a := m_mu + sig_mu * xi in
  let tau := m_mu - m_pi in
  a - m_pi = tau + sig_mu * xi /\
  rho_from_densities m_pi m_mu sig_pi sig_mu a = rho_compact_R sig_pi sig_mu tau xi /\
  rho_compact_R sig_pi sig_mu tau xi = rho_expanded_tau_xi sig_pi sig_mu tau xi.
Proof.
  intros Hspi Hsmu; cbv zeta.
  split; [apply eq01_v0001_policy_gap_residual | apply eq02_v0001_gaussian_importance_ratio; assumption].
Qed.

Theorem v0032_eq03b_force_factorization
  (s : nat) (fstar_tbl f_learned_tbl : Vec) (F_tr sig_pi rho Delta R_act : R) :
  sig_pi <> 0 ->
  force_w_v0032 s fstar_tbl f_learned_tbl F_tr rho Delta =
    mult_kc_v0032 s fstar_tbl f_learned_tbl F_tr * (rho * Delta) /\
  force_pi_v0032 s fstar_tbl f_learned_tbl F_tr sig_pi rho Delta R_act =
    mult_ka_v0032 s fstar_tbl f_learned_tbl F_tr * (rho * Delta * R_act / (sig_pi^2)).
Proof.
  intro Hspi; unfold force_w_v0032, force_pi_v0032, force_w, force_pi; split; ring.
Qed.

Definition micro_step_v0032 (h : V0001Hyper) (N M B : nat)
                             (phi psi : nat -> Vec)
                             (fstar_tbl f_learned_tbl : Vec) (F_tr_b : nat -> R)
                             (X : Param3) (batch : nat -> TransitionSample)
                             (mu_signal : nat -> R) : Param3 :=
  let scale_w  := eta_w_h h  / (INR B * sqrt (INR N)) in
  let scale_pi := eta_pi_h h / (INR B * sqrt (INR M)) in
  let scale_mu := eta_mu_h h / (INR B * sqrt (INR M)) in
  {|
    p_w := fun j =>
      p_w X j + scale_w * sumN B (fun b =>
        let e := batch b in
        let m_p := proj_pi M psi (p_pi X) (s_cur e) in
        let m_m := proj_mu M (b_mu_h h) psi (p_mu X) (s_cur e) in
        let tau := m_m - m_p in
        let R_a := tau + sig_mu_h h * xi_act e in
        let rho := rho_compact_R (sig_pi_h h) (sig_mu_h h) tau (xi_act e) in
        let del := r_ext e + gamma_h h * proj_V N phi (p_w X) (s_next e)
                           - proj_V N phi (p_w X) (s_cur e) in
        force_w_v0032 (s_cur e) fstar_tbl f_learned_tbl (F_tr_b b) rho del * phi (s_cur e) j);
    p_pi := fun j =>
      p_pi X j + scale_pi * sumN B (fun b =>
        let e := batch b in
        let m_p := proj_pi M psi (p_pi X) (s_cur e) in
        let m_m := proj_mu M (b_mu_h h) psi (p_mu X) (s_cur e) in
        let tau := m_m - m_p in
        let R_a := tau + sig_mu_h h * xi_act e in
        let rho := rho_compact_R (sig_pi_h h) (sig_mu_h h) tau (xi_act e) in
        let del := r_ext e + gamma_h h * proj_V N phi (p_w X) (s_next e)
                           - proj_V N phi (p_w X) (s_cur e) in
        force_pi_v0032 (s_cur e) fstar_tbl f_learned_tbl (F_tr_b b) (sig_pi_h h) rho del R_a * psi (s_cur e) j);
    p_mu := fun j =>
      p_mu X j + scale_mu * sumN B (fun b =>
        let e := batch b in
        mu_signal b * psi (s_cur e) j)
  |}.

Theorem v0032_eq04_behavior_sector_frozen
  (eta_w eta_pi : R) (N M B : nat)
  (phi psi : nat -> Vec) (fstar_tbl f_learned_tbl : Vec) (F_tr_b : nat -> R)
  (X : Param3) (batch : nat -> TransitionSample) (sig1 sig2 : nat -> R) :
  let h := V0001_canonical eta_w eta_pi in
  micro_step_v0032 h N M B phi psi fstar_tbl f_learned_tbl F_tr_b X batch sig1 =
  micro_step_v0032 h N M B phi psi fstar_tbl f_learned_tbl F_tr_b X batch sig2 /\
  p_mu (micro_step_v0032 h N M B phi psi fstar_tbl f_learned_tbl F_tr_b X batch sig1) = p_mu X.
Proof.
  cbv zeta; unfold micro_step_v0032, V0001_canonical; cbn [eta_mu_h p_mu].
  split; [f_equal |]; apply functional_extensionality; intro j; unfold Rdiv; ring.
Qed.

(* Stages 2 & 3: Multi-Step Dirac-Fourier Feature Current Split for V0032 *)
Definition wrap_aux_v0032 (aux_base : AuxFieldsB) (s_of : nat -> nat)
                           (fstar_tbl f_learned_tbl : Vec) (F_tr_b : nat -> R) : AuxFieldsB := {|
  Del_b    := Del_b aux_base;
  tau_b    := tau_b aux_base;
  Delhat_b := Delhat_b aux_base;
  tauhat_b := tauhat_b aux_base;
  Fw_b     := fun b => mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b) * Fw_b aux_base b;
  Fpi_b    := fun b => mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b) * Fpi_b aux_base b;
  Fmu_b    := Fmu_b aux_base
|}.

Definition curr_phi_v0032 (N : nat) (cw : R) (w_R : Vec) (Xn Xhat : Param3)
                           (aux_base : AuxFieldsB) (s_of : nat -> nat)
                           (fstar_tbl f_learned_tbl : Vec) (F_tr_b : nat -> R) (b : nat) : Vec :=
  fun j =>
    - cw * mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b) * Fw_b aux_base b * p_w Xhat j
    - (/ sqrt (INR N)) * Delhat_b aux_base b * (w_R j - p_w Xn j).

Definition curr_psi_v0032 (M : nat) (cpi cmu : R) (Xn Xhat : Param3)
                           (aux_base : AuxFieldsB) (s_of : nat -> nat)
                           (fstar_tbl f_learned_tbl : Vec) (F_tr_b : nat -> R) (b : nat) : Vec :=
  fun j =>
    - cpi * mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b) * Fpi_b aux_base b * p_pi Xhat j
    - cmu * Fmu_b aux_base b * p_mu Xhat j
    - (/ sqrt (INR M)) * tauhat_b aux_base b * (p_mu Xn j - p_pi Xn j).

Theorem v0032_eq07_multi_step_fourier_split
  (L N M B : nat) (gamma b_mu cw cpi cmu : R)
  (phi psi : nat -> nat -> Vec) (w_R : Vec)
  (X_path Xhat_path J_path : nat -> Param3)
  (aux_base_path : nat -> AuxFieldsB) (s_of s_next_of : nat -> nat -> nat)
  (fstar_path f_learned_path : nat -> Vec) (F_tr_path : nat -> nat -> R) :
  sumN L (fun n =>
    S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
      (phi n) (psi n) w_R (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
      (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))
      (s_of n) (s_next_of n)) =
  sumN L (fun n =>
    S_kin_src_aux_step N M B b_mu (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
      (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))) +
  sumN L (fun n =>
    sumN B (fun b =>
      dot N (curr_phi_v0032 N cw w_R (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
               (fstar_path n) (f_learned_path n) (F_tr_path n) b) (phi n (s_of n b)) +
      dot N (curr_phi_next N gamma (X_path n) (aux_base_path n) b) (phi n (s_next_of n b)) +
      dot M (curr_psi_v0032 M cpi cmu (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
               (fstar_path n) (f_learned_path n) (F_tr_path n) b) (psi n (s_of n b)))).
Proof.
  rewrite (eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu phi psi w_R
             X_path Xhat_path J_path
             (fun n => wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))
             s_of s_next_of).
  f_equal; apply sumN_ext; intros n _; unfold S_feature_linear_step; apply sumN_ext; intros b _.
  assert (Hphi :
    curr_phi N cw w_R (X_path n) (Xhat_path n)
      (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n)) b =
    curr_phi_v0032 N cw w_R (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
      (fstar_path n) (f_learned_path n) (F_tr_path n) b).
  { apply functional_extensionality; intro j; unfold curr_phi, curr_phi_v0032, wrap_aux_v0032; cbn [Fw_b Delhat_b]; ring. }
  assert (Hpsi :
    curr_psi M cpi cmu (X_path n) (Xhat_path n)
      (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n)) b =
    curr_psi_v0032 M cpi cmu (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
      (fstar_path n) (f_learned_path n) (F_tr_path n) b).
  { apply functional_extensionality; intro j; unfold curr_psi, curr_psi_v0032, wrap_aux_v0032; cbn [Fpi_b Fmu_b tauhat_b]; ring. }
  rewrite Hphi, Hpsi; reflexivity.
Qed.

(* Stages 4, 5 & 6: Multiplier-Modulated Collective Order Parameters & 3-Part Macro Action Split *)
Theorem v0032_eq11_12_weighted_macro_action_split
  (N M B : nat) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3)
  (s_of : nat -> nat) (fstar_tbl f_learned_tbl : Vec) (F_tr_b : nat -> R)
  (yD ytau Fw_base Fpi_base Fmu_base : nat -> R)
  (OP : CollectiveOP) (L : ConjugateOP) :
  (0 < B)%nat ->
  let B_r := INR B in
  let cw := kw / sqrt B_r in
  let cpi := kpi / sqrt B_r in
  let cmu := kmu / sqrt B_r in
  let kc_b := fun b => mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b) in
  let ka_b := fun b => mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b) in
  let Fw_cfg  := fun b => kc_b b * Fw_base b in
  let Fpi_cfg := fun b => ka_b b * Fpi_base b in
  H_DD OP = h_DD N KB (inv_sN^2) gamma w_R (p_w X) ->
  H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
  H_tautau OP = h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X) ->
  U_wD OP = r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
  U_wtau OP = r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
  U_piD OP = r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
  U_pitau OP = r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
  U_muD OP = r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
  U_mutau OP = r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
  B_r * Q_ww OP = sumN B (fun b => (kc_b b)^2 * (Fw_base b * Fw_base b)) ->
  B_r * Q_pipi OP = sumN B (fun b => (ka_b b)^2 * (Fpi_base b * Fpi_base b)) ->
  B_r * Q_mumu OP = sumN B (fun b => Fmu_base b * Fmu_base b) ->
  B_r * Q_wpi OP = sumN B (fun b => (kc_b b * ka_b b) * (Fw_base b * Fpi_base b)) ->
  B_r * Q_wmu OP = sumN B (fun b => kc_b b * (Fw_base b * Fmu_base b)) ->
  B_r * Q_pimu OP = sumN B (fun b => ka_b b * (Fpi_base b * Fmu_base b)) ->
  S_collective_pair B_r OP L +
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
  sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw_cfg b) (Fpi_cfg b) (Fmu_base b) OP L) =
  sumN B (fun b =>
    S_GA_expanded_RHS N M KB cw (Fw_cfg b) (yD b) inv_sN gamma cpi (Fpi_cfg b) cmu (Fmu_base b) (ytau b) inv_sM w_R X Xhat).
Proof.
  intros HB; cbv zeta.
  intros H1 H2 H3 U1 U2 U3 U4 U5 U6 Q1 Q2 Q3 Q4 Q5 Q6.
  set (kc_b := fun b => mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)).
  set (ka_b := fun b => mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)).
  set (Fw_cfg := fun b => kc_b b * Fw_base b).
  set (Fpi_cfg := fun b => ka_b b * Fpi_base b).
  apply (eq12_macro_action_three_part_split N M B KB inv_sN inv_sM gamma kw kpi kmu
           w_R X Xhat yD ytau Fw_cfg Fpi_cfg Fmu_base OP L HB H1 H2 H3 U1 U2 U3 U4 U5 U6).
  - rewrite Q1; apply sumN_ext; intros b _; unfold Fw_cfg, kc_b; ring.
  - rewrite Q2; apply sumN_ext; intros b _; unfold Fpi_cfg, ka_b; ring.
  - exact Q3.
  - rewrite Q4; apply sumN_ext; intros b _; unfold Fw_cfg, Fpi_cfg, kc_b, ka_b; ring.
  - rewrite Q5; apply sumN_ext; intros b _; unfold Fw_cfg, kc_b; ring.
  - rewrite Q6; apply sumN_ext; intros b _; unfold Fpi_cfg, ka_b; ring.
Qed.
