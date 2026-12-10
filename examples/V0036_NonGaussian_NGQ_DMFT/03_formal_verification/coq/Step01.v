From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition FGF_Z (S_cnt : nat) (p_cur : nat -> R)
    (P_mu : nat -> nat -> R) : ComplexVal :=
  mkC (exp 0 *
        (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) /
         sumN S_cnt p_cur)) 0.

Theorem v0036_ngq_step01_markov_trace_fgf :
  forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur /\
    FGF_Z S_cnt p_cur P_mu = mkC 1 0.
Proof.
  intros S_cnt p_cur P_mu Hrow Hmass.
  split.
  - apply v0032_eq00_markov_marginal_mass_conservation.
    exact Hrow.
  - unfold FGF_Z.
    replace (exp 0 *
             (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) /
              sumN S_cnt p_cur)) with 1.
    + reflexivity.
    + rewrite (v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu Hrow).
      rewrite Hmass.
      rewrite exp_0.
      field; lra.
Qed.
