From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0078_step04_gaussian_bilinear_expansion :
  forall (Kvar Jcurr g : R) (K4 : nat -> nat -> R) (J4 : nat -> R),
    Kvar <> 0 ->
    (forall i j : nat, K4 i j = K4 j i) ->
    (exp (- (g ^ 2%nat / (2 * Kvar) + Jcurr * g)) =
       exp (- ((g + Kvar * Jcurr) ^ 2%nat / (2 * Kvar))) *
       exp (Kvar * Jcurr ^ 2%nat / 2)) /\
    (- (1 / 2) *
       sumN 4%nat (fun i : nat => J4 i * sumN 4%nat (fun j : nat => K4 i j * J4 j)) =
     - (1 / 2) *
       (K4 0%nat 0%nat * J4 0%nat ^ 2%nat + K4 1%nat 1%nat * J4 1%nat ^ 2%nat +
        K4 2%nat 2%nat * J4 2%nat ^ 2%nat + K4 3%nat 3%nat * J4 3%nat ^ 2%nat +
        2 * K4 0%nat 1%nat * J4 0%nat * J4 1%nat +
        2 * K4 0%nat 2%nat * J4 0%nat * J4 2%nat +
        2 * K4 0%nat 3%nat * J4 0%nat * J4 3%nat +
        2 * K4 1%nat 2%nat * J4 1%nat * J4 2%nat +
        2 * K4 1%nat 3%nat * J4 1%nat * J4 3%nat +
        2 * K4 2%nat 3%nat * J4 2%nat * J4 3%nat)).
Proof.
  intros Kvar Jcurr g K4 J4 HK Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - assert (HK2 : 2 * Kvar <> 0) by (intro Hc; apply HK; lra).
    assert (Hcompl :
      g ^ 2%nat / (2 * Kvar) + Jcurr * g =
      (g + Kvar * Jcurr) ^ 2%nat / (2 * Kvar) - Kvar * Jcurr ^ 2%nat / 2).
    { field; repeat split; try lra; try assumption. }
    rewrite Hcompl.
    replace (- ((g + Kvar * Jcurr) ^ 2%nat / (2 * Kvar) -
                Kvar * Jcurr ^ 2%nat / 2))
      with (- ((g + Kvar * Jcurr) ^ 2%nat / (2 * Kvar)) +
            Kvar * Jcurr ^ 2%nat / 2) by lra.
    rewrite exp_plus.
    reflexivity.
  - assert (Hsum :
      sumN 4%nat (fun i : nat => J4 i * sumN 4%nat (fun j : nat => K4 i j * J4 j)) =
      K4 0%nat 0%nat * J4 0%nat ^ 2%nat + K4 1%nat 1%nat * J4 1%nat ^ 2%nat +
      K4 2%nat 2%nat * J4 2%nat ^ 2%nat + K4 3%nat 3%nat * J4 3%nat ^ 2%nat +
      2 * K4 0%nat 1%nat * J4 0%nat * J4 1%nat +
      2 * K4 0%nat 2%nat * J4 0%nat * J4 2%nat +
      2 * K4 0%nat 3%nat * J4 0%nat * J4 3%nat +
      2 * K4 1%nat 2%nat * J4 1%nat * J4 2%nat +
      2 * K4 1%nat 3%nat * J4 1%nat * J4 3%nat +
      2 * K4 2%nat 3%nat * J4 2%nat * J4 3%nat).
    { cbn [sumN].
      rewrite (Hsym 1%nat 0%nat), (Hsym 2%nat 0%nat), (Hsym 3%nat 0%nat),
              (Hsym 2%nat 1%nat), (Hsym 3%nat 1%nat), (Hsym 3%nat 2%nat).
      ring. }
    rewrite Hsum.
    reflexivity.
Qed.
