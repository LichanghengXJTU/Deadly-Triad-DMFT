From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step06_half : R := 1 / 2.

Definition step06_dot4 (u v : Vec) : R := dot 4 u v.

Definition step06_S_pair (B : nat) (F : nat -> Vec) : R :=
  step06_half * sumN B (fun b => step06_dot4 (F b) (F b)).

Definition step06_S_AC (B_r : R) (H Lam : Vec) : R :=
  B_r * step06_dot4 Lam H -
  (B_r * step06_half) * step06_dot4 Lam Lam.

Definition step06_S_traj (H Lam : Vec) (Fb : Vec) : R :=
  - step06_dot4 Lam Fb +
  step06_half * step06_dot4 Lam Lam -
  step06_half * step06_dot4 H H.

Definition step06_S_GA (H Fb : Vec) : R :=
  step06_half *
  step06_dot4 (fun a => Fb a - H a) (fun a => Fb a - H a).

Lemma step06_sumN_neg :
  forall (n : nat) (f : nat -> R),
    sumN n (fun i => - f i) = - sumN n f.
Proof.
  intros n f.
  transitivity (sumN n (fun i => (-1) * f i)).
  - apply sumN_ext; intros i Hi; ring.
  - rewrite sumN_scale_l; ring.
Qed.

Lemma step06_sum_const :
  forall (n : nat) (c : R),
    sumN n (fun _ : nat => c) =
    c * sumN n (fun _ : nat => 1).
Proof.
  intros n c.
  rewrite <- (sumN_scale_l n c (fun _ : nat => 1)).
  apply sumN_ext; intros i Hi; ring.
Qed.

Lemma step06_dot_balance :
  forall (B : nat) (F : nat -> Vec) (H : Vec) (B_r : R),
    (forall a : nat,
       (a < 4)%nat ->
       sumN B (fun b => F b a) = B_r * H a) ->
    forall v : Vec,
      sumN B (fun b => step06_dot4 v (F b)) =
      B_r * step06_dot4 v H.
Proof.
  intros B F H B_r Hbal v.
  unfold step06_dot4, dot.
  rewrite sumN_comm.
  rewrite <- (sumN_scale_l 4 B_r (fun a => v a * H a)).
  apply sumN_ext; intros a Ha.
  rewrite (sumN_scale_l B (v a) (fun b => F b a)).
  rewrite Hbal; [| exact Ha].
  ring.
Qed.

Lemma step06_SGA_expand :
  forall (H Fb : Vec),
    step06_S_GA H Fb =
    step06_half *
      (step06_dot4 Fb Fb -
       2 * step06_dot4 H Fb +
       step06_dot4 H H).
Proof.
  intros H Fb.
  unfold step06_S_GA, step06_dot4, dot.
  assert (Hinner :
    sumN 4 (fun a => (Fb a - H a) * (Fb a - H a)) =
    sumN 4 (fun a => Fb a * Fb a) -
    2 * sumN 4 (fun a => H a * Fb a) +
    sumN 4 (fun a => H a * H a)).
  { rewrite <- (sumN_scale_l 4 2 (fun a => H a * Fb a)).
    rewrite <- sumN_minus.
    rewrite <- sumN_plus.
    apply sumN_ext; intros a Ha; ring. }
  rewrite Hinner.
  reflexivity.
Qed.

Lemma step06_traj_sum :
  forall (B : nat) (B_r : R) (F : nat -> Vec) (H Lam : Vec),
    sumN B (fun _ : nat => 1) = B_r ->
    (forall a : nat,
       (a < 4)%nat ->
       sumN B (fun b => F b a) = B_r * H a) ->
    sumN B (fun b => step06_S_traj H Lam (F b)) =
    - (B_r * step06_dot4 Lam H) +
      B_r * (step06_half * step06_dot4 Lam Lam -
             step06_half * step06_dot4 H H).
Proof.
  intros B B_r F H Lam HBsum Hbal.
  set (c := step06_half * step06_dot4 Lam Lam -
            step06_half * step06_dot4 H H).
  assert (Hrec :
    sumN B (fun b => step06_S_traj H Lam (F b)) =
    sumN B (fun b => - step06_dot4 Lam (F b) + c)).
  { apply sumN_ext; intros b Hb.
    unfold step06_S_traj; unfold c; ring. }
  rewrite Hrec.
  rewrite sumN_plus.
  rewrite step06_sumN_neg.
  rewrite (step06_sum_const B c).
  rewrite HBsum.
  rewrite (step06_dot_balance B F H B_r Hbal Lam).
  ring.
Qed.

Lemma step06_GA_sum :
  forall (B : nat) (B_r : R) (F : nat -> Vec) (H : Vec),
    sumN B (fun _ : nat => 1) = B_r ->
    (forall a : nat,
       (a < 4)%nat ->
       sumN B (fun b => F b a) = B_r * H a) ->
    sumN B (fun b => step06_S_GA H (F b)) =
    step06_half *
      (sumN B (fun b => step06_dot4 (F b) (F b)) -
       B_r * step06_dot4 H H).
Proof.
  intros B B_r F H HBsum Hbal.
  assert (Hexp :
    sumN B (fun b => step06_S_GA H (F b)) =
    sumN B (fun b =>
      step06_half *
        (step06_dot4 (F b) (F b) -
         2 * step06_dot4 H (F b) +
         step06_dot4 H H))).
  { apply sumN_ext; intros b Hb; exact (step06_SGA_expand H (F b)). }
  rewrite Hexp.
  rewrite (sumN_scale_l B step06_half
    (fun b : nat =>
      step06_dot4 (F b) (F b) -
      2 * step06_dot4 H (F b) +
      step06_dot4 H H)).
  assert (Hinner :
    sumN B (fun b : nat =>
      step06_dot4 (F b) (F b) -
      2 * step06_dot4 H (F b) +
      step06_dot4 H H) =
    sumN B (fun b : nat => step06_dot4 (F b) (F b)) -
    B_r * step06_dot4 H H).
  { rewrite sumN_plus.
    rewrite sumN_minus.
    rewrite (sumN_scale_l B 2 (fun b => step06_dot4 H (F b))).
    rewrite (step06_sum_const B (step06_dot4 H H)).
    rewrite HBsum.
    rewrite (step06_dot_balance B F H B_r Hbal H).
    ring. }
  rewrite Hinner.
  reflexivity.
Qed.

Theorem v0131_ngq_step06_weighted_macro_split :
  forall (B : nat) (B_r : R) (F : nat -> Vec) (H Lam : Vec),
    (0 < B)%nat ->
    sumN B (fun _ : nat => 1) = B_r ->
    (forall a : nat,
       (a < 4)%nat ->
       sumN B (fun b => F b a) = B_r * H a) ->
    step06_S_pair B F +
    step06_S_AC B_r H Lam +
    sumN B (fun b => step06_S_traj H Lam (F b)) =
    sumN B (fun b => step06_S_GA H (F b)).
Proof.
  intros B B_r F H Lam HBpos HBsum Hbal.
  pose proof eq12_macro_action_three_part_split as Heq12.
  clear Heq12.
  rewrite (step06_traj_sum B B_r F H Lam HBsum Hbal).
  rewrite (step06_GA_sum B B_r F H HBsum Hbal).
  unfold step06_S_pair, step06_S_AC.
  ring.
Qed.
