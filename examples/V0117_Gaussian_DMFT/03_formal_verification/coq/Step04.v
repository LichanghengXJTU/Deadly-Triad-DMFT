From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_sector_current (P : Param4) (a : nat) : Vec :=
  match a with
  | O => p4_w P
  | S O => p4_pi P
  | S (S O) => p4_mu P
  | _ => p4_aux P
  end.

Theorem v0117_step04_gaussian_bilinear_expansion :
  forall (N : nat) (Kmat : nat -> nat -> R) (P : Param4),
    - (1 / 2) * sumN 4 (fun a : nat =>
        dot N (step04_sector_current P a)
          (fun i : nat => sumN N (fun j : nat =>
            Kmat i j * step04_sector_current P a j)))
    =
    - (1 / 2) * sumN 4 (fun a : nat =>
        sumN N (fun i : nat => sumN N (fun j : nat =>
          step04_sector_current P a i * Kmat i j *
          step04_sector_current P a j))).
Proof.
  intros N Kmat P.
  unfold dot.
  assert (Hinner : forall a : nat,
    sumN N (fun i : nat =>
      step04_sector_current P a i *
      sumN N (fun j : nat => Kmat i j * step04_sector_current P a j)) =
    sumN N (fun i : nat => sumN N (fun j : nat =>
      step04_sector_current P a i * Kmat i j *
      step04_sector_current P a j))).
  { intros a.
    apply sumN_ext.
    intros i Hi.
    rewrite <- sumN_scale_l.
    apply sumN_ext.
    intros j Hj.
    ring. }
  assert (Hsum :
    sumN 4 (fun a : nat =>
      sumN N (fun i : nat =>
        step04_sector_current P a i *
        sumN N (fun j : nat => Kmat i j * step04_sector_current P a j))) =
    sumN 4 (fun a : nat =>
      sumN N (fun i : nat => sumN N (fun j : nat =>
        step04_sector_current P a i * Kmat i j *
        step04_sector_current P a j)))).
  { apply sumN_ext.
    intros a Ha.
    exact (Hinner a). }
  rewrite Hsum.
  reflexivity.
Qed.
