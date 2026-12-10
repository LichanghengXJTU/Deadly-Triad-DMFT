From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition v0033_FGF_Z (J_w J_pi J_mu w theta_pi theta_mu : R) : ComplexVal :=
  mkC (exp (J_w * w + J_pi * theta_pi + J_mu * theta_mu)) 0.

Theorem v0033_ngq_step01_markov_trace_fgf :
  forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (w theta_pi theta_mu : R),
    (forall s : nat, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
     sumN S_cnt p_cur) /\
    (v0033_FGF_Z 0 0 0 w theta_pi theta_mu = mkC 1 0).
Proof.
  intros S_cnt p_cur P_mu w theta_pi theta_mu Hrow.
  split.
  - rewrite (sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)).
    apply sumN_ext.
    intros s Hs.
    rewrite (sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)).
    assert (Hsum : sumN S_cnt (fun sp => P_mu s sp) = 1) by (apply Hrow; exact Hs).
    rewrite Hsum.
    ring.
  - unfold v0033_FGF_Z.
    replace (0 * w + 0 * theta_pi + 0 * theta_mu) with 0 by ring.
    rewrite exp_0.
    reflexivity.
Qed.
