From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition FGF_Z
  (N : nat) (Jw Jpi Jmu : Vec) (w thpi thmu : Vec) : ComplexVal :=
  mkC (exp (dot N Jw w + dot N Jpi thpi + dot N Jmu thmu)) 0.

Lemma FGF_Z_zero_dot : forall (N : nat) (v : Vec),
  dot N (fun _ : nat => 0) v = 0.
Proof.
  intros N v.
  unfold dot.
  assert (H : sumN N (fun j : nat => (fun _ : nat => 0) j * v j)
            = sumN N (fun _ : nat => 0)).
  { apply sumN_ext.
    intros i Hi.
    simpl.
    ring. }
  rewrite H.
  apply sumN_zero.
Qed.

Theorem v0032_ngq_step01_markov_trace_fgf :
  forall (S_cnt : nat) (p_cur : Vec) (P_mu : nat -> nat -> R)
         (N : nat) (w thpi thmu : Vec),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
       = sumN S_cnt p_cur) /\
    (FGF_Z N (fun _ : nat => 0) (fun _ : nat => 0) (fun _ : nat => 0)
       w thpi thmu = mkC 1 0).
Proof.
  intros S_cnt p_cur P_mu N w thpi thmu Hmarkov.
  split.
  - apply v0032_eq00_markov_marginal_mass_conservation.
    exact Hmarkov.
  - unfold FGF_Z.
    rewrite (FGF_Z_zero_dot N w).
    rewrite (FGF_Z_zero_dot N thpi).
    rewrite (FGF_Z_zero_dot N thmu).
    replace (0 + 0 + 0) with 0 by ring.
    rewrite exp_0.
    reflexivity.
Qed.
