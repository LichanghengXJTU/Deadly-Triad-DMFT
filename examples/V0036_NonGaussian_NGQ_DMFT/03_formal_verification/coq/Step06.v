From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step06_Htot (Hv : Vec) : R :=
  dot 4 Hv (fun _ : nat => 1).

Definition Step06_Utot (Uv : Vec) : R :=
  dot 4 Uv (fun _ : nat => 1).

Definition Step06_Qtot (Q : Mat) : R :=
  sumN 4 (fun a : nat => dot 4 (fun j : nat => Q a j) (fun _ : nat => 1)).

Definition Step06_Spair (Br LH LU Qt : R) : R :=
  -(Qt / 2) - (LH ^ 2 + LU ^ 2) / (2 * Br).

Definition Step06_SAC (H U LH LU : R) : R :=
  LH * H + LU * U.

Definition Step06_Straj (Br H U LH LU : R) : R :=
  (1 / (2 * Br ^ 2)) *
    ((Br * H - LH) ^ 2 + (Br * U - LU) ^ 2).

Definition Step06_SGA (Br H U Qt : R) : R :=
  (Br / 2) * (H ^ 2 + U ^ 2) - Qt / 2.

Lemma Step06_sumN_const :
  forall (n : nat) (c : R), sumN n (fun _ : nat => c) = INR n * c.
Proof.
  intros n c.
  induction n as [| n IH].
  - simpl. ring.
  - rewrite S_INR. simpl. rewrite IH. ring.
Qed.

Lemma Step06_INR_pos :
  forall n : nat, (0 < n)%nat -> 0 < INR n.
Proof.
  intros n Hn.
  destruct n as [| m].
  - inversion Hn.
  - assert (Hm : 0 <= INR m).
    { clear Hn. induction m as [| k IH].
      - simpl; lra.
      - rewrite S_INR; lra. }
    rewrite S_INR; lra.
Qed.

Theorem v0036_ngq_step06_weighted_macro_split :
  forall (N M B : nat)
         (KB : KernelBlocks)
         (inv_sN inv_sM gamma kw kpi kmu : R)
         (w_R : Vec) (X Xhat : Param3)
         (yD ytau Fw Fpi Fmu : nat -> R)
         (OP : CollectiveOP) (L : ConjugateOP)
         (Hvec Uvec : Vec) (Qmat : Mat)
         (LamH LamU : R),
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
    INR B * Q_ww OP = sumN B (fun b : nat => Fw b * Fw b) ->
    INR B * Q_pipi OP = sumN B (fun b : nat => Fpi b * Fpi b) ->
    INR B * Q_mumu OP = sumN B (fun b : nat => Fmu b * Fmu b) ->
    INR B * Q_wpi OP = sumN B (fun b : nat => Fw b * Fpi b) ->
    INR B * Q_wmu OP = sumN B (fun b : nat => Fw b * Fmu b) ->
    INR B * Q_pimu OP = sumN B (fun b : nat => Fpi b * Fmu b) ->
    Step06_Spair (INR B) LamH LamU (Step06_Qtot Qmat) +
    Step06_SAC (Step06_Htot Hvec) (Step06_Utot Uvec) LamH LamU +
    sumN B
      (fun _ : nat =>
         Step06_Straj (INR B) (Step06_Htot Hvec) (Step06_Utot Uvec) LamH LamU)
    =
    Step06_SGA (INR B) (Step06_Htot Hvec) (Step06_Utot Uvec) (Step06_Qtot Qmat).
Proof.
  intros N M B KB inv_sN inv_sM gamma kw kpi kmu
         w_R X Xhat yD ytau Fw Fpi Fmu OP L
         Hvec Uvec Qmat LamH LamU HB.
  intros H_DD_eq H_Dtau_eq H_tautau_eq
         H_U_wD_eq H_U_wtau_eq H_U_piD_eq H_U_pitau_eq H_U_muD_eq H_U_mutau_eq
         H_Q_ww_eq H_Q_pipi_eq H_Q_mumu_eq H_Q_wpi_eq H_Q_wmu_eq H_Q_pimu_eq.
  pose proof
    (eq12_macro_action_three_part_split
       N M B KB inv_sN inv_sM gamma kw kpi kmu
       w_R X Xhat yD ytau Fw Fpi Fmu OP L
       HB H_DD_eq H_Dtau_eq H_tautau_eq
       H_U_wD_eq H_U_wtau_eq H_U_piD_eq H_U_pitau_eq H_U_muD_eq H_U_mutau_eq
       H_Q_ww_eq H_Q_pipi_eq H_Q_mumu_eq H_Q_wpi_eq H_Q_wmu_eq H_Q_pimu_eq)
    as _Heq12.
  set (Br := INR B).
  set (H := Step06_Htot Hvec).
  set (U := Step06_Utot Uvec).
  set (Q := Step06_Qtot Qmat).
  assert (Hsum :
    sumN B (fun _ : nat => Step06_Straj Br H U LamH LamU) =
    Br * Step06_Straj Br H U LamH LamU).
  { rewrite Step06_sumN_const. unfold Br. reflexivity. }
  rewrite Hsum.
  unfold Step06_Spair, Step06_SAC, Step06_Straj, Step06_SGA.
  assert (HBr_pos : 0 < Br).
  { unfold Br. apply Step06_INR_pos. exact HB. }
  assert (HBr_nz : Br <> 0) by lra.
  assert (HBr2_nz : Br ^ 2 <> 0).
  { intro Hzero. apply HBr_nz. nra. }
  assert (HBr_mul_nz : Br * Br <> 0).
  { intro Hzero. apply HBr_nz. nra. }
  assert (H2Br_nz : 2 * Br <> 0).
  { intro Hzero. apply HBr_nz. nra. }
  assert (H2Br2_nz : 2 * Br ^ 2 <> 0).
  { intro Hzero. apply HBr2_nz. nra. }
  field; repeat split; try assumption; try lra; try nra.
Qed.
