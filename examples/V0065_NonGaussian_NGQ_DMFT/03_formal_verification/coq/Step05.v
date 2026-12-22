From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_kc (f_eta rho Delta : nat -> R) (b : nat) : R :=
  f_eta b * (rho b * Delta b).

Definition Step05_ka (Ftr rho Delta Ract : nat -> R) (sigpi2 : R) (b : nat) : R :=
  Ftr b * (rho b * Delta b) * (Ract b / sigpi2).

Theorem v0065_ngq_step05_trace_Q_parameters :
  forall (B : nat) (sigpi2 : R)
         (f_eta rho Delta Ftr Ract : nat -> R),
    0 < sigpi2 ->
    ( sumN B (fun b : nat => Step05_kc f_eta rho Delta b * Step05_kc f_eta rho Delta b)
      = sumN B (fun b : nat => (f_eta b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) )
 /\ ( sumN B (fun b : nat =>
            Step05_kc f_eta rho Delta b *
            Step05_ka Ftr rho Delta Ract sigpi2 b)
      = sumN B (fun b : nat =>
            f_eta b * Ftr b * (rho b) ^ 2 * (Delta b) ^ 2 *
            (Ract b / sigpi2)) )
 /\ ( sumN B (fun b : nat =>
            Step05_ka Ftr rho Delta Ract sigpi2 b *
            Step05_ka Ftr rho Delta Ract sigpi2 b)
      = sumN B (fun b : nat =>
            (Ftr b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 *
            (Ract b) ^ 2 / (sigpi2 ^ 2)) ).
Proof.
  intros B sigpi2 f_eta rho Delta Ftr Ract Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext. intros b Hb. unfold Step05_kc. ring.
  - apply sumN_ext. intros b Hb. unfold Step05_kc, Step05_ka.
    field; repeat split; try lra; try nra.
  - apply sumN_ext. intros b Hb. unfold Step05_ka.
    field; repeat split; try lra; try nra.
Qed.
