From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition v0025_zeroVec : Vec := fun _ : nat => 0%R.

Definition v0025_FGF_Z
  (N : nat) (p_cur : Vec)
  (Jw Jpi Jmu w theta_pi theta_mu : Vec) : ComplexVal :=
  mkC
    (sumN N
      (fun s : nat =>
        p_cur s *
        exp (Jw s * w s + Jpi s * theta_pi s + Jmu s * theta_mu s)))
    0%R.

Theorem v0025_ngq_step01_markov_trace_fgf :
  forall (S_cnt : nat) (p_cur : Vec) (P_mu : nat -> nat -> R)
         (w theta_pi theta_mu : Vec),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 /\
     v0025_FGF_Z S_cnt p_cur v0025_zeroVec v0025_zeroVec v0025_zeroVec
       w theta_pi theta_mu = mkC 1%R 0%R).
Proof.
  intros S_cnt p_cur P_mu w theta_pi theta_mu HP Hp.
  assert (Hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
      = sumN S_cnt p_cur).
  { apply v0032_eq00_markov_marginal_mass_conservation.
    exact HP. }
  assert (Hzero :
      sumN S_cnt
        (fun s : nat =>
          p_cur s *
          exp (v0025_zeroVec s * w s +
               v0025_zeroVec s * theta_pi s +
               v0025_zeroVec s * theta_mu s))
      = sumN S_cnt p_cur).
  { apply sumN_ext.
    intros i Hi.
    unfold v0025_zeroVec.
    replace (0%R * w i + 0%R * theta_pi i + 0%R * theta_mu i)
      with 0%R by ring.
    rewrite exp_0.
    ring. }
  split.
  - exact Hmass.
  - split.
    + rewrite Hmass.
      exact Hp.
    + unfold v0025_FGF_Z.
      rewrite Hzero.
      rewrite Hp.
      reflexivity.
Qed.
