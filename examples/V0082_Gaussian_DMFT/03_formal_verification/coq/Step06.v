From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0082_step06_macro_action_three_part_split :
  forall (Nn Mm Bb : nat) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : R)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : nat -> R)
    (OP : CollectiveOP) (L : ConjugateOP),
    (0 < Bb)%nat ->
    let B_r := INR Bb in
    let cw := kw / sqrt B_r in
    let cpi := kpi / sqrt B_r in
    let cmu := kmu / sqrt B_r in
    H_DD OP = h_DD Nn KB (inv_sN^2) gamma w_R (p_w X) ->
    H_Dtau OP = h_Dtau Nn Mm KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
    H_tautau OP = h_tautau Mm KB (inv_sM^2) (p_pi X) (p_mu X) ->
    U_wD OP = r_wD Nn KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
    U_wtau OP = r_wtau Nn Mm KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
    U_piD OP = r_piD Nn Mm KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
    U_pitau OP = r_pitau Mm KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
    U_muD OP = r_muD Nn Mm KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
    U_mutau OP = r_mutau Mm KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
    B_r * Q_ww OP = sumN Bb (fun b => Fw b * Fw b) ->
    B_r * Q_pipi OP = sumN Bb (fun b => Fpi b * Fpi b) ->
    B_r * Q_mumu OP = sumN Bb (fun b => Fmu b * Fmu b) ->
    B_r * Q_wpi OP = sumN Bb (fun b => Fw b * Fpi b) ->
    B_r * Q_wmu OP = sumN Bb (fun b => Fw b * Fmu b) ->
    B_r * Q_pimu OP = sumN Bb (fun b => Fpi b * Fmu b) ->
    S_collective_pair B_r OP L +
    S_AC_exponent Nn Mm KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN Bb (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN Bb (fun b =>
      S_GA_expanded_RHS Nn Mm KB cw (Fw b) (yD b) inv_sN gamma cpi
        (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat).
Proof.
  exact eq12_macro_action_three_part_split.
Qed.
