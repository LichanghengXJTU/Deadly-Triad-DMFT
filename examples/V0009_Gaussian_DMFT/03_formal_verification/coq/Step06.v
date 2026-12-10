From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Record V0009_Terms := V0009_mk {
  V0009_H_DD : R;
  V0009_H_Dtau : R;
  V0009_H_tautau : R;
  V0009_U_wD : R;
  V0009_U_wtau : R;
  V0009_U_piD : R;
  V0009_U_pitau : R;
  V0009_U_muD : R;
  V0009_U_mutau : R;
  V0009_Q_ww : R;
  V0009_Q_pipi : R;
  V0009_Q_mumu : R;
  V0009_Q_wpi : R;
  V0009_Q_wmu : R;
  V0009_Q_pimu : R
}.

Fixpoint V0009_sumN (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => V0009_sumN k f + f k
  end.

Definition V0009_dot (L OP : V0009_Terms) : R :=
  V0009_H_DD L * V0009_H_DD OP +
  V0009_H_Dtau L * V0009_H_Dtau OP +
  V0009_H_tautau L * V0009_H_tautau OP +
  V0009_U_wD L * V0009_U_wD OP +
  V0009_U_wtau L * V0009_U_wtau OP +
  V0009_U_piD L * V0009_U_piD OP +
  V0009_U_pitau L * V0009_U_pitau OP +
  V0009_U_muD L * V0009_U_muD OP +
  V0009_U_mutau L * V0009_U_mutau OP +
  V0009_Q_ww L * V0009_Q_ww OP +
  V0009_Q_pipi L * V0009_Q_pipi OP +
  V0009_Q_mumu L * V0009_Q_mumu OP +
  V0009_Q_wpi L * V0009_Q_wpi OP +
  V0009_Q_wmu L * V0009_Q_wmu OP +
  V0009_Q_pimu L * V0009_Q_pimu OP.

Definition V0009_lag (N : nat) (L OP : nat -> V0009_Terms) : R :=
  V0009_sumN N (fun n => V0009_dot (L n) (OP n)).

Definition V0009_pair (ii2 : R) (N : nat) (L OP : nat -> V0009_Terms) : R :=
  ii2 * V0009_lag N L OP.

Definition V0009_ac (ii2 SGAsum : R) (N : nat)
           (L OPHat : nat -> V0009_Terms) : R :=
  SGAsum - ii2 * V0009_lag N L OPHat.

Definition V0009_traj (ii2 : R) (N : nat)
           (L OP OPHat : nat -> V0009_Terms) : R :=
  ii2 * V0009_lag N L OPHat - ii2 * V0009_lag N L OP.

Lemma v0009_cancel : forall a b s : R, a + (s - b) + (b - a) = s.
Proof.
  intros a b s.
  ring.
Qed.

Theorem v0009_step06_macro_action_three_part_split :
  forall (N B : nat) (SGA : nat -> R) (ii2 : R)
         (L OP OPHat : nat -> V0009_Terms),
    V0009_pair ii2 N L OP +
    V0009_ac ii2 (V0009_sumN B SGA) N L OPHat +
    V0009_traj ii2 N L OP OPHat =
    V0009_sumN B SGA.
Proof.
  intros N B SGA ii2 L OP OPHat.
  unfold V0009_pair, V0009_ac, V0009_traj.
  apply v0009_cancel.
Qed.
