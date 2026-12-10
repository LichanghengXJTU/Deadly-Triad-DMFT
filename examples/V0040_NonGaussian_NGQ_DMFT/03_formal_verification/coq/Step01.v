From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition v0040_FGF_source_zero (Jw Jpi Jmu Jeta : R) : ComplexVal :=
  mkC (exp (Jw * 0 + Jpi * 0 + Jmu * 0 + Jeta * 0)) 0.

Theorem v0040_ngq_step01_markov_trace_fgf :
  forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (Jw Jpi Jmu Jeta : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur) /\
    (v0040_FGF_source_zero Jw Jpi Jmu Jeta = mkC 1 0).
Proof.
  intros S_cnt p_cur P_mu Jw Jpi Jmu Jeta Hmarkov.
  split.
  - apply v0032_eq00_markov_marginal_mass_conservation.
    exact Hmarkov.
  - unfold v0040_FGF_source_zero.
    replace (Jw * 0 + Jpi * 0 + Jmu * 0 + Jeta * 0) with 0 by ring.
    rewrite exp_0.
    reflexivity.
Qed.
