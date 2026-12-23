From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_current (N : nat) (P : Param4) (q : Vec) : nat -> R :=
  fun i : nat =>
    match i with
    | 0%nat => dot N (p4_w P) q
    | 1%nat => dot N (p4_pi P) q
    | 2%nat => dot N (p4_mu P) q
    | _ => dot N (p4_aux P) q
    end.

Theorem v0170_step04_gaussian_bilinear_expansion :
  forall (Kvar g Jcurr : R) (N : nat) (P : Param4) (q : Vec)
         (K : nat -> nat -> R),
    Kvar <> 0 ->
    (forall i j : nat, K i j = K j i) ->
    ( - (g ^ 2 / (2 * Kvar)) - Jcurr * g =
        - ((g + Kvar * Jcurr) ^ 2 / (2 * Kvar))
          + (1 / 2) * Kvar * Jcurr ^ 2 )
    /\
    ( - ((1 / 2) *
            sumN 4%nat (fun i : nat =>
              sumN 4%nat (fun j : nat =>
                K i j * Step04_current N P q i * Step04_current N P q j)))
      =
      - ( (1 / 2) *
            ( K 0%nat 0%nat * Step04_current N P q 0%nat * Step04_current N P q 0%nat
            + K 1%nat 1%nat * Step04_current N P q 1%nat * Step04_current N P q 1%nat
            + K 2%nat 2%nat * Step04_current N P q 2%nat * Step04_current N P q 2%nat
            + K 3%nat 3%nat * Step04_current N P q 3%nat * Step04_current N P q 3%nat )
        + ( K 0%nat 1%nat * Step04_current N P q 0%nat * Step04_current N P q 1%nat
          + K 0%nat 2%nat * Step04_current N P q 0%nat * Step04_current N P q 2%nat
          + K 0%nat 3%nat * Step04_current N P q 0%nat * Step04_current N P q 3%nat
          + K 1%nat 2%nat * Step04_current N P q 1%nat * Step04_current N P q 2%nat
          + K 1%nat 3%nat * Step04_current N P q 1%nat * Step04_current N P q 3%nat
          + K 2%nat 3%nat * Step04_current N P q 2%nat * Step04_current N P q 3%nat ) ) ).
Proof.
  intros Kvar g Jcurr N P q K HK Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - assert (H2K : 2 * Kvar <> 0) by (intro Hc; apply HK; lra).
    field; repeat match goal with |- _ /\ _ => split end;
      try lra; try nra; try exact H2K; try exact HK.
  - cbn [sumN Step04_current].
    assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat) by apply Hsym.
    assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat) by apply Hsym.
    assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat) by apply Hsym.
    assert (H30 : K 3%nat 0%nat = K 0%nat 3%nat) by apply Hsym.
    assert (H31 : K 3%nat 1%nat = K 1%nat 3%nat) by apply Hsym.
    assert (H32 : K 3%nat 2%nat = K 2%nat 3%nat) by apply Hsym.
    rewrite H10, H20, H21, H30, H31, H32.
    field; repeat match goal with |- _ /\ _ => split end;
      try lra; try nra.
Qed.
