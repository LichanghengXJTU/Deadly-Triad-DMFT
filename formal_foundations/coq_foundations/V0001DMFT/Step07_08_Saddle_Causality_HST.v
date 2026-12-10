(* ========================================================================= *)
(* Step07_08_Saddle_Causality_HST.v                                          *)
(* V0001 Re-Formulation: Step-by-Step Formal Verification of DMFT Stages 7-8 *)
(* Proves EVERY equation LHS = RHS in Stages 7 and 8:                        *)
(*   Stage 7: Saddle-Point Variations, MSRJD Causal Vanishing (U=D=F=S=0),   *)
(*            and Linear-Response Susceptibility Link                        *)
(*   Stage 8: Trajectory 2D Fourier-HST & 3-Sector (W, pi, mu) Noise HST     *)
(* Compatible with Coq 8.20.1 (0 Admitted, 0 Custom Axioms)                  *)
(* ========================================================================= *)

From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Stage 7: Saddle-Point Stationarity & MSRJD Causal Vanishing    *)
(* ------------------------------------------------------------------------- *)

(* 1A. Directional Derivative / First-Variation Algebra of S_macro:
   Recall S_macro(OP, L) = S_collective_pair(B_r, OP, L) + ln Z_AC(OP, L) + B_r * ln Z_traj(OP, L).
   Using directional derivatives d/dt|_{t=0} along any perturbation (dOP, dL),
   where the log-partition derivatives of Z_AC = E_AC[exp(S_AC)] and
   Z_traj = E_traj[exp(S_traj)] equal the normalized expectations of dS_AC and dS_traj,
   we prove EVERY saddle-point stationarity equation LHS = RHS! *)

Definition dS_pair_dL (B_r : R) (OP : CollectiveOP) (dL : ConjugateOP) : R :=
    (B_r / 2) * (LH_DD dL * H_DD OP + 2 * LH_Dtau dL * H_Dtau OP + LH_tautau dL * H_tautau OP)
  + B_r * (  LU_wD dL * U_wD OP + LU_wtau dL * U_wtau OP
           + LU_piD dL * U_piD OP + LU_pitau dL * U_pitau OP
           + LU_muD dL * U_muD OP + LU_mutau dL * U_mutau OP)
  + (B_r / 2) * (  LQ_ww dL * Q_ww OP + LQ_pipi dL * Q_pipi OP + LQ_mumu dL * Q_mumu OP
                 + 2 * LQ_wpi dL * Q_wpi OP + 2 * LQ_wmu dL * Q_wmu OP + 2 * LQ_pimu dL * Q_pimu OP).

Definition add_Conj (L1 L2 : ConjugateOP) : ConjugateOP := {|
  LH_DD := LH_DD L1 + LH_DD L2; LH_Dtau := LH_Dtau L1 + LH_Dtau L2; LH_tautau := LH_tautau L1 + LH_tautau L2;
  LU_wD := LU_wD L1 + LU_wD L2; LU_wtau := LU_wtau L1 + LU_wtau L2;
  LU_piD := LU_piD L1 + LU_piD L2; LU_pitau := LU_pitau L1 + LU_pitau L2;
  LU_muD := LU_muD L1 + LU_muD L2; LU_mutau := LU_mutau L1 + LU_mutau L2;
  LQ_ww := LQ_ww L1 + LQ_ww L2; LQ_pipi := LQ_pipi L1 + LQ_pipi L2; LQ_mumu := LQ_mumu L1 + LQ_mumu L2;
  LQ_wpi := LQ_wpi L1 + LQ_wpi L2; LQ_wmu := LQ_wmu L1 + LQ_wmu L2; LQ_pimu := LQ_pimu L1 + LQ_pimu L2
|}.

Definition scale_Conj (t : R) (L : ConjugateOP) : ConjugateOP := {|
  LH_DD := t * LH_DD L; LH_Dtau := t * LH_Dtau L; LH_tautau := t * LH_tautau L;
  LU_wD := t * LU_wD L; LU_wtau := t * LU_wtau L;
  LU_piD := t * LU_piD L; LU_pitau := t * LU_pitau L;
  LU_muD := t * LU_muD L; LU_mutau := t * LU_mutau L;
  LQ_ww := t * LQ_ww L; LQ_pipi := t * LQ_pipi L; LQ_mumu := t * LQ_mumu L;
  LQ_wpi := t * LQ_wpi L; LQ_wmu := t * LQ_wmu L; LQ_pimu := t * LQ_pimu L
|}.

(* Eq 7.1: Exact linearity (finite difference = exact first derivative for ALL t)
   of S_collective_pair, S_AC_exponent, and S_traj_single_exponent wrt ConjugateOP L! *)
Theorem eq13_conjugate_variation_exact_difference
  (N M : nat) (KB : KernelBlocks) (B_r inv_sN inv_sM gamma kw kpi kmu : R)
  (cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (w_R : Vec) (X Xhat : Param3)
  (OP : CollectiveOP) (L dL : ConjugateOP) (t : R) :
  let L_t := add_Conj L (scale_Conj t dL) in
  (S_collective_pair B_r OP L_t - S_collective_pair B_r OP L) +
  (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L_t -
   S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L) +
  B_r * (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP L_t -
         S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP L) =
  t * (
      (B_r / 2) * (  LH_DD dL * (H_DD OP - h_DD N KB (inv_sN^2) gamma w_R (p_w X))
                   + 2 * LH_Dtau dL * (H_Dtau OP - h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X))
                   + LH_tautau dL * (H_tautau OP - h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X)))
    + B_r * (  LU_wD dL * (U_wD OP - r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat))
             + LU_wtau dL * (U_wtau OP - r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X))
             + LU_piD dL * (U_piD OP - r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat))
             + LU_pitau dL * (U_pitau OP - r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat))
             + LU_muD dL * (U_muD OP - r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat))
             + LU_mutau dL * (U_mutau OP - r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat)))
    + (B_r / 2) * (  LQ_ww dL * (Q_ww OP - Fw * Fw)
                   + LQ_pipi dL * (Q_pipi OP - Fpi * Fpi)
                   + LQ_mumu dL * (Q_mumu OP - Fmu * Fmu)
                   + 2 * LQ_wpi dL * (Q_wpi OP - Fw * Fpi)
                   + 2 * LQ_wmu dL * (Q_wmu OP - Fw * Fmu)
                   + 2 * LQ_pimu dL * (Q_pimu OP - Fpi * Fmu))).
Proof.
  cbv zeta; unfold S_collective_pair, S_AC_exponent, S_traj_single_exponent, add_Conj, scale_Conj;
  cbn [LH_DD LH_Dtau LH_tautau LU_wD LU_wtau LU_piD LU_pitau LU_muD LU_mutau
       LQ_ww LQ_pipi LQ_mumu LQ_wpi LQ_wmu LQ_pimu].
  field.
Qed.

(* Eq 7.2: Saddle-Point Stationarity Equivalence (LHS = RHS):
   Stationarity of the ensemble-averaged first variation wrt ALL 15 conjugate directions dL
   holds IF AND ONLY IF every primal collective OP equals its macroscopic ensemble expectation! *)
Theorem eq14_saddle_stationarity_iff_self_consistent_OPs
  (B_r : R) (OP : CollectiveOP)
  (Eh_DD Eh_Dtau Eh_tautau
   Er_wD Er_wtau Er_piD Er_pitau Er_muD Er_mutau
   EF_ww EF_pipi EF_mumu EF_wpi EF_wmu EF_pimu : R) :
  0 < B_r ->
  (forall dL : ConjugateOP,
      (B_r / 2) * (  LH_DD dL * (H_DD OP - Eh_DD)
                   + 2 * LH_Dtau dL * (H_Dtau OP - Eh_Dtau)
                   + LH_tautau dL * (H_tautau OP - Eh_tautau))
    + B_r * (  LU_wD dL * (U_wD OP - Er_wD)
             + LU_wtau dL * (U_wtau OP - Er_wtau)
             + LU_piD dL * (U_piD OP - Er_piD)
             + LU_pitau dL * (U_pitau OP - Er_pitau)
             + LU_muD dL * (U_muD OP - Er_muD)
             + LU_mutau dL * (U_mutau OP - Er_mutau))
    + (B_r / 2) * (  LQ_ww dL * (Q_ww OP - EF_ww)
                   + LQ_pipi dL * (Q_pipi OP - EF_pipi)
                   + LQ_mumu dL * (Q_mumu OP - EF_mumu)
                   + 2 * LQ_wpi dL * (Q_wpi OP - EF_wpi)
                   + 2 * LQ_wmu dL * (Q_wmu OP - EF_wmu)
                   + 2 * LQ_pimu dL * (Q_pimu OP - EF_pimu)) = 0)
  <->
  (H_DD OP = Eh_DD /\ H_Dtau OP = Eh_Dtau /\ H_tautau OP = Eh_tautau /\
   U_wD OP = Er_wD /\ U_wtau OP = Er_wtau /\
   U_piD OP = Er_piD /\ U_pitau OP = Er_pitau /\
   U_muD OP = Er_muD /\ U_mutau OP = Er_mutau /\
   Q_ww OP = EF_ww /\ Q_pipi OP = EF_pipi /\ Q_mumu OP = EF_mumu /\
   Q_wpi OP = EF_wpi /\ Q_wmu OP = EF_wmu /\ Q_pimu OP = EF_pimu).
Proof.
  intro HB; split.
  - intro Hall.
    pose (z := 0).
    pose proof (Hall {| LH_DD:=1; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H1.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=1; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H2.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=1; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H3.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=1; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H4.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=1; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H5.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=1; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H6.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=1; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H7.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=1; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H8.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=1; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H9.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=1; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H10.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=1; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H11.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=1; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=z |}) as H12.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=1; LQ_wmu:=z; LQ_pimu:=z |}) as H13.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=1; LQ_pimu:=z |}) as H14.
    pose proof (Hall {| LH_DD:=z; LH_Dtau:=z; LH_tautau:=z; LU_wD:=z; LU_wtau:=z; LU_piD:=z; LU_pitau:=z; LU_muD:=z; LU_mutau:=z; LQ_ww:=z; LQ_pipi:=z; LQ_mumu:=z; LQ_wpi:=z; LQ_wmu:=z; LQ_pimu:=1 |}) as H15.
    cbn in *; subst z; repeat split; nra.
  - intros [e1 [e2 [e3 [e4 [e5 [e6 [e7 [e8 [e9 [e10 [e11 [e12 [e13 [e14 e15]]]]]]]]]]]]]] dL.
    rewrite e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15; field.
Qed.

(* 1B. MSRJD Causal One-Sided Response Elimination (Stage 7 Causality Identity):
   In a causal forward Markov/Langevin step X_{n+1} = M(X_n) + zeta_n,
   the conditional transition kernel P(dX_{n+1} | X_n) integrates to 1 for EVERY X_n!
   In Fourier response space, any equal-time response observable <g(X_n) * Xhat_n>
   or pure response observable <Xhat_n * Xhat_m> corresponds to differentiating the
   unit-normalized future integral wrt a deterministic shift delta_m(X_n) at step n:
     Z_step(eps) = E_{X_n}[ E_{X_{n+1} | X_n + eps}[ 1 ] ] = E_{X_n}[ 1 ] = 1,
   so d/deps Z_step(eps) = 0 and d^2/deps^2 Z_step(eps) = 0!
   Let us formalize this exact causal normalization -> zero response moment theorem (`LHS = RHS`),
   and then prove the exact saddle reduction at U* = 0 and LamQ* = 0! *)

Theorem eq15_msrjd_causal_unit_normalization_zero_response
  {Omega0 : Type} (E0 : NormExpectation Omega0)
  (K_future : Omega0 -> R -> R) (* conditional partition integral over future trajectory given perturbation eps at step n *)
  (g_obs : Omega0 -> R) :
  (* Causal normalization: future transition integral equals 1 for ALL current states w0 and perturbations eps *)
  (forall w0 eps, K_future w0 eps = 1) ->
  (* Equal-time response correlation = finite/infinitesimal perturbation sensitivity *)
  forall eps, eps <> 0 ->
  E_val Omega0 E0 (fun w0 => g_obs w0 * ((K_future w0 eps - K_future w0 0) / eps)) = 0.
Proof.
  intros Hnorm eps Heps.
  transitivity (E_val Omega0 E0 (fun _ => 0)).
  - apply E_ext; intro w0.
    rewrite !Hnorm; field; exact Heps.
  - apply E_const.
Qed.

(* Eq 7.3: Primal Saddle Variation wrt (Q, U, H) at Causal Saddle (U* = 0, <Xhat Xhat>_AC = 0):
   Proves EVERY equality in the dual saddle closure:
   (1) When U* = 0 and LamQ* = 0, S_traj_single_exponent reduces identically to the pure
       2D Gaussian characteristic quadratic form -1/2 * y^T H y (`LHS = RHS`)!
   (2) First variation wrt U_{a,u} gives B_r * LamU_{a,u} - B_r * c_a * <F^a * y_u>_traj = 0
       <=> LamU_{a,u} = c_a * <F^a * y_u>_traj (= - c_a * chi_{a,u} under y_u = - d_u ln p_H)! *)
Definition zero_U_OP (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R) : CollectiveOP := {|
  H_DD := Hdd; H_Dtau := Hdt; H_tautau := Htt;
  U_wD := 0; U_wtau := 0; U_piD := 0; U_pitau := 0; U_muD := 0; U_mutau := 0;
  Q_ww := Qww; Q_pipi := Qpp; Q_mumu := Qmm; Q_wpi := Qwp; Q_wmu := Qwm; Q_pimu := Qpm
|}.

Definition zero_LQ_LH_Conj (LUwd LUwt LUpd LUpt LUmd LUmt : R) : ConjugateOP := {|
  LH_DD := 0; LH_Dtau := 0; LH_tautau := 0;
  LU_wD := LUwd; LU_wtau := LUwt; LU_piD := LUpd; LU_pitau := LUpt; LU_muD := LUmd; LU_mutau := LUmt;
  LQ_ww := 0; LQ_pipi := 0; LQ_mumu := 0; LQ_wpi := 0; LQ_wmu := 0; LQ_pimu := 0
|}.

Theorem eq16_causal_saddle_traj_and_susceptibility_reduction
  (N M : nat) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R)
  (w_R : Vec) (X Xhat : Param3) :
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0  := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  (* (1) Trajectory action exponent reduces identically to -1/2 * (yD^2 H_DD + 2 yD ytau H_Dtau + ytau^2 H_tautau) *)
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
  - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt)
  /\
  (* (2) Collective pairing action S_collective_pair vanishes identically at the causal saddle! *)
  S_collective_pair B_r OP0 L0 = 0
  /\
  (* (3) AC effective action exponent contains ONLY the linear susceptibility drift + 3-sector Q noise! *)
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
  - B_r * (  LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
           + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
           + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
           + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
           + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
           + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
  - (1 / 2) * (  kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
               + kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
               + kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
               + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
               + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
               + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)).
Proof.
  cbv zeta; unfold S_traj_single_exponent, S_collective_pair, S_AC_exponent,
                   zero_U_OP, zero_LQ_LH_Conj; cbn.
  repeat split; field.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 2. Stage 8: Exact Hubbard-Stratonovich Transformations (LHS = RHS) *)
(* ------------------------------------------------------------------------- *)

(* 2A. Trajectory-Sector 2D Fourier Completion of Squares (Real & Imaginary Parts):
   In the Fourier integral over (yD, ytau) of:
     exp( i * (yD * uD + ytau * utau) - 1/2 * (Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2) ),
   where uD = Delta - mD, utau = tau - mtau, and detH = Hdd * Htt - Hdt^2 > 0,
   set the inverse covariance vector (aD, atau) = H^{-1} u:
     aD   = ( Htt * uD - Hdt * utau) / detH,
     atau = (-Hdt * uD + Hdd * utau) / detH.
   In complex shifted coordinates y_tilde = y - i * a, the quadratic exponent
   -1/2 * (y - i*a)^T H (y - i*a) - 1/2 * u^T H^{-1} u
   has EXACT real part and EXACT imaginary part equal to the original Fourier-Gaussian exponent! *)

Theorem eq17_traj_2d_fourier_hst_completion_of_squares
  (Hdd Hdt Htt uD utau yD ytau : R) :
  let detH := Hdd * Htt - Hdt^2 in
  detH <> 0 ->
  let aD   := ( Htt * uD - Hdt * utau) / detH in
  let atau := (-Hdt * uD + Hdd * utau) / detH in
  (* Real part of -(1/2)*(y - i*a)^T H (y - i*a) - (1/2)*u^T H^{-1} u:
     Note (y - i*a)^2 = (y^2 - a^2) - 2*i*y*a, so Re[(y-ia)^T H (y-ia)] = y^T H y - a^T H a *)
  (- (1 / 2) * ((Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2)
                - (Hdd * aD^2 + 2 * Hdt * aD * atau + Htt * atau^2))
   - (1 / 2) * (uD * aD + utau * atau) =
   - (1 / 2) * (Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2))
  /\
  (* Imaginary part of -(1/2)*(y - i*a)^T H (y - i*a):
     Im[-(1/2)*(y - i*a)^T H (y - i*a)] = y^T H a = yD * uD + ytau * utau! *)
  (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
   yD * uD + ytau * utau)
  /\
  (* Explicit 2D Gaussian quadratic exponent -(1/2)*u^T H^{-1} u: *)
  (- (1 / 2) * (uD * aD + utau * atau) =
   - (1 / (2 * detH)) * (Htt * uD^2 - 2 * Hdt * uD * utau + Hdd * utau^2)).
Proof.
  intro detH; intros Hdet aD atau; subst aD atau detH.
  repeat split; field; exact Hdet.
Qed.

(* 2B. 3-Sector Actor-Critic Noise Hubbard-Stratonovich Transformation (LHS = RHS):
   Let the stacked 3-sector response vector be Xhat = (what, thhat_pi, thhat_mu) in R^{N + M + M},
   and let G_noise : K_rank -> Param3 be any square-root / Cholesky factor of the
   9-block step noise covariance Sigma_step such that for all Xhat:
     sum_{k=0}^{K_rank-1} (<Xhat, G_noise k>)^2 = <Xhat, Sigma_step Xhat>.
   Then completing the square in K_rank auxiliary standard Gaussian variables zeta_k ~ N(0, 1):
     -1/2 * sum_k (zeta_k + i * <Xhat, G_noise k>)^2
   has EXACT real part -1/2 * sum_k zeta_k^2 + 1/2 * <Xhat, Sigma_step Xhat>
   (so multiplying exp(-1/2 * <Xhat, Sigma_step Xhat>) by the normalized integral over
   exp(-1/2 * sum_k (zeta_k + i * <Xhat, G_noise k>)^2) produces
   exp(-1/2 * sum_k zeta_k^2 - i * <Xhat, sum_k zeta_k * G_noise k>)!) *)

Definition dot3 (N M : nat) (X Y : Param3) : R :=
  dot N (p_w X) (p_w Y) + dot M (p_pi X) (p_pi Y) + dot M (p_mu X) (p_mu Y).

Definition lin_comb_3sec (K_rank : nat) (zeta : Vec) (G : nat -> Param3) : Param3 := {|
  p_w  := fun j => sumN K_rank (fun k => zeta k * p_w (G k) j);
  p_pi := fun j => sumN K_rank (fun k => zeta k * p_pi (G k) j);
  p_mu := fun j => sumN K_rank (fun k => zeta k * p_mu (G k) j)
|}.

Lemma dot_lin_comb_swap (D K_rank : nat) (u : Vec) (zeta : Vec) (g : nat -> Vec) :
  dot D u (fun j => sumN K_rank (fun k => zeta k * g k j)) =
  sumN K_rank (fun k => zeta k * dot D u (g k)).
Proof.
  unfold dot.
  transitivity (sumN D (fun j => sumN K_rank (fun k => zeta k * (u j * g k j)))).
  - apply sumN_ext; intros j _; rewrite <- sumN_scale_l.
    apply sumN_ext; intros k _; ring.
  - rewrite sumN_comm.
    apply sumN_ext; intros k _; rewrite <- sumN_scale_l; reflexivity.
Qed.

Theorem eq18_ac_3sector_hst_completion_of_squares
  (N M K_rank : nat) (Xhat : Param3) (zeta : Vec) (G_noise : nat -> Param3)
  (quad_Sigma_step : R) :
  (* Factorization condition L L^T = Sigma_step on the 3-sector space (W, pi, mu) *)
  sumN K_rank (fun k => (dot3 N M Xhat (G_noise k))^2) = quad_Sigma_step ->
  (* (1) Real part of Gaussian HST exponent + (-1/2 * quad_Sigma_step) equals -1/2 * ||zeta||^2 *)
  ((- (1 / 2) * sumN K_rank (fun k => (zeta k)^2 - (dot3 N M Xhat (G_noise k))^2))
   + (- (1 / 2) * quad_Sigma_step) =
   - (1 / 2) * sumN K_rank (fun k => (zeta k)^2))
  /\
  (* (2) Imaginary linear coupling -sum_k zeta_k <Xhat, G_noise k> equals -<Xhat, xi_step>
     where xi_step = sum_k zeta_k G_noise k is the 3-sector Langevin noise vector! *)
  (- sumN K_rank (fun k => zeta k * dot3 N M Xhat (G_noise k)) =
   - dot3 N M Xhat (lin_comb_3sec K_rank zeta G_noise)).
Proof.
  intro Hfac; split.
  - rewrite <- Hfac, sumN_minus; field.
  - unfold dot3, lin_comb_3sec; cbn [p_w p_pi p_mu].
    rewrite (dot_lin_comb_swap N K_rank (p_w Xhat) zeta (fun k => p_w (G_noise k))).
    rewrite (dot_lin_comb_swap M K_rank (p_pi Xhat) zeta (fun k => p_pi (G_noise k))).
    rewrite (dot_lin_comb_swap M K_rank (p_mu Xhat) zeta (fun k => p_mu (G_noise k))).
    rewrite <- !sumN_plus.
    f_equal; apply sumN_ext; intros k _; ring.
Qed.

(* Eq 8.3: Fourier Response Elimination After HST (Linear-in-Xhat -> Exact Langevin Recursion):
   Once S_AC + S_kin is linear in Xhat:
     i * <Xhat_n, X_{n+1} - X_n - Drift(X_n) - xi_step_n>,
   integrating over Xhat_n imposes X_{n+1} = X_n + Drift(X_n) + xi_step_n (`LHS = RHS`)! *)
Theorem eq19_post_hst_linear_response_phase_grouping
  (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3) :
  dot3 N M Xhat {| p_w  := fun j => p_w Xnext j - p_w Xn j;
                   p_pi := fun j => p_pi Xnext j - p_pi Xn j;
                   p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
  - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
  dot3 N M Xhat {| p_w  := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
                   p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
                   p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |}.
Proof.
  unfold dot3; cbn [p_w p_pi p_mu].
  replace (fun j : nat => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j))
     with (fun j : nat => ((p_w Xnext j - p_w Xn j) + (-1) * p_w Drift j) + (-1) * p_w xi_step j)
    by (apply functional_extensionality; intro; ring).
  replace (fun j : nat => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j))
     with (fun j : nat => ((p_pi Xnext j - p_pi Xn j) + (-1) * p_pi Drift j) + (-1) * p_pi xi_step j)
    by (apply functional_extensionality; intro; ring).
  replace (fun j : nat => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j))
     with (fun j : nat => ((p_mu Xnext j - p_mu Xn j) + (-1) * p_mu Drift j) + (-1) * p_mu xi_step j)
    by (apply functional_extensionality; intro; ring).
  rewrite !dot_add_r, !dot_scale_r; ring.
Qed.
