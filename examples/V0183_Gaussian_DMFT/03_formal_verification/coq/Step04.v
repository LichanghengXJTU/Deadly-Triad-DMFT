From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_current (P : Param4) : Vec :=
  fun i => p4_w P i + p4_pi P i + p4_mu P i + p4_aux P i.

Theorem v0183_step04_gaussian_bilinear_expansion :
  forall (P : Param4) (Kmat : Mat) (Kvar Jcurr g : R),
    0 < Kvar ->
    (forall i j : nat, Kmat i j = Kmat j i) ->
    (exp (- (g ^ 2 / (2 * Kvar)) - Jcurr * g) =
     exp (Kvar * Jcurr ^ 2 / 2) *
     exp (- ((g + Kvar * Jcurr) ^ 2 / (2 * Kvar)))) /\
    (- (1 / 2) *
       sumN 4%nat (fun i =>
         Step04_current P i *
         sumN 4%nat (fun j => Kmat i j * Step04_current P j)) =
     - (1 / 2) *
       (sumN 4%nat (fun i =>
          Kmat i i * Step04_current P i * Step04_current P i) +
        2 * (Kmat 0%nat 1%nat * Step04_current P 0%nat * Step04_current P 1%nat +
             Kmat 0%nat 2%nat * Step04_current P 0%nat * Step04_current P 2%nat +
             Kmat 0%nat 3%nat * Step04_current P 0%nat * Step04_current P 3%nat +
             Kmat 1%nat 2%nat * Step04_current P 1%nat * Step04_current P 2%nat +
             Kmat 1%nat 3%nat * Step04_current P 1%nat * Step04_current P 3%nat +
             Kmat 2%nat 3%nat * Step04_current P 2%nat * Step04_current P 3%nat))).
Proof.
  intros P Kmat Kvar Jcurr g HKpos HKsym.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - rewrite <- exp_plus.
    f_equal.
    field; lra.
  - assert (Hsum :
      sumN 4%nat (fun i =>
        Step04_current P i *
        sumN 4%nat (fun j => Kmat i j * Step04_current P j)) =
      sumN 4%nat (fun i =>
        Kmat i i * Step04_current P i * Step04_current P i) +
      2 * (Kmat 0%nat 1%nat * Step04_current P 0%nat * Step04_current P 1%nat +
           Kmat 0%nat 2%nat * Step04_current P 0%nat * Step04_current P 2%nat +
           Kmat 0%nat 3%nat * Step04_current P 0%nat * Step04_current P 3%nat +
           Kmat 1%nat 2%nat * Step04_current P 1%nat * Step04_current P 2%nat +
           Kmat 1%nat 3%nat * Step04_current P 1%nat * Step04_current P 3%nat +
           Kmat 2%nat 3%nat * Step04_current P 2%nat * Step04_current P 3%nat)).
    { cbn [sumN].
      assert (H10 : Kmat 1%nat 0%nat = Kmat 0%nat 1%nat) by apply HKsym.
      assert (H20 : Kmat 2%nat 0%nat = Kmat 0%nat 2%nat) by apply HKsym.
      assert (H30 : Kmat 3%nat 0%nat = Kmat 0%nat 3%nat) by apply HKsym.
      assert (H21 : Kmat 2%nat 1%nat = Kmat 1%nat 2%nat) by apply HKsym.
      assert (H31 : Kmat 3%nat 1%nat = Kmat 1%nat 3%nat) by apply HKsym.
      assert (H32 : Kmat 3%nat 2%nat = Kmat 2%nat 3%nat) by apply HKsym.
      rewrite H10, H20, H30, H21, H31, H32.
      ring.
    }
    rewrite Hsum.
    reflexivity.
Qed.
