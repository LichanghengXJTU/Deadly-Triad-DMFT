From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_sector_current (P : Param3) (i : nat) : R :=
  match i with
  | 0%nat => p_w P 0%nat
  | 1%nat => p_pi P 0%nat
  | _ => p_mu P 0%nat
  end.

Theorem v0227_step04_gaussian_bilinear_expansion :
  forall (P : Param3) (K : Mat),
    (forall i j : nat, K i j = K j i) ->
    - (1 / 2) *
      sumN 3
        (fun i : nat =>
           sumN 3
             (fun j : nat =>
                K i j * step04_sector_current P i * step04_sector_current P j)) =
    - (1 / 2) *
      (K 0%nat 0%nat * step04_sector_current P 0%nat * step04_sector_current P 0%nat +
       K 1%nat 1%nat * step04_sector_current P 1%nat * step04_sector_current P 1%nat +
       K 2%nat 2%nat * step04_sector_current P 2%nat * step04_sector_current P 2%nat +
       2 * K 0%nat 1%nat * step04_sector_current P 0%nat * step04_sector_current P 1%nat +
       2 * K 0%nat 2%nat * step04_sector_current P 0%nat * step04_sector_current P 2%nat +
       2 * K 1%nat 2%nat * step04_sector_current P 1%nat * step04_sector_current P 2%nat).
Proof.
  intros P K Hsym.
  unfold step04_sector_current, sumN.
  simpl.
  rewrite (Hsym 1%nat 0%nat), (Hsym 2%nat 0%nat), (Hsym 2%nat 1%nat).
  field; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
