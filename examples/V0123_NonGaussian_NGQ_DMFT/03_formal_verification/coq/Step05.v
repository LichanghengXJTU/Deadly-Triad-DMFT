From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_Qww (B : nat) (K : nat -> nat -> R)
    (aw kc : nat -> R) : R :=
  sumN B (fun b => sumN B (fun bp =>
    (kc b * kc bp) * (aw b * aw bp) * K b bp)).

Definition Step05_Qpp (B : nat) (K : nat -> nat -> R)
    (ap ka : nat -> R) : R :=
  sumN B (fun b => sumN B (fun bp =>
    (ka b * ka bp) * (ap b * ap bp) * K b bp)).

Definition Step05_Qwp (B : nat) (K : nat -> nat -> R)
    (aw ap kc ka : nat -> R) : R :=
  sumN B (fun b => sumN B (fun bp =>
    (kc b * ka bp) * (aw b * ap bp) * K b bp)).

Definition Step05_Qtot (B : nat) (K : nat -> nat -> R)
    (aw ap kc ka : nat -> R) : R :=
  Step05_Qww B K aw kc + Step05_Qpp B K ap ka
  + 2 * Step05_Qwp B K aw ap kc ka.

Definition Step05_Qmix (B : nat) (K : nat -> nat -> R)
    (aw ap kc ka : nat -> R) : R :=
  sumN B (fun b => sumN B (fun bp =>
    ((kc b * aw b) + (ka b * ap b)) *
    ((kc bp * aw bp) + (ka bp * ap bp)) * K b bp)).

Lemma Step05_sum4 : forall (n : nat) (f1 f2 f3 f4 : nat -> R),
  sumN n (fun i => f1 i + f2 i + f3 i + f4 i) =
  sumN n f1 + sumN n f2 + sumN n f3 + sumN n f4.
Proof.
  intros n f1 f2 f3 f4.
  repeat rewrite sumN_plus.
  ring.
Qed.

Lemma Step05_cross_sym :
  forall (B : nat) (K : nat -> nat -> R)
         (fc pp : nat -> R),
    (forall b bp, K b bp = K bp b) ->
    sumN B (fun b => sumN B (fun bp => pp b * fc bp * K b bp)) =
    sumN B (fun b => sumN B (fun bp => fc b * pp bp * K b bp)).
Proof.
  intros B K fc pp HK.
  rewrite sumN_comm.
  apply sumN_ext; intros i Hi.
  apply sumN_ext; intros j Hj.
  rewrite (HK j i).
  ring.
Qed.

Theorem v0123_ngq_step05_trace_Q_parameters :
  forall (B : nat) (K : nat -> nat -> R)
         (aw ap kc ka : nat -> R),
    (forall b bp, K b bp = K bp b) ->
    (Step05_Qww B K aw kc =
       sumN B (fun b => sumN B (fun bp =>
         (kc b * aw b) * (kc bp * aw bp) * K b bp)))
    /\ (Step05_Qpp B K ap ka =
       sumN B (fun b => sumN B (fun bp =>
         (ka b * ap b) * (ka bp * ap bp) * K b bp)))
    /\ (Step05_Qwp B K aw ap kc ka =
       sumN B (fun b => sumN B (fun bp =>
         (kc b * aw b) * (ka bp * ap bp) * K b bp)))
    /\ (Step05_Qtot B K aw ap kc ka =
        Step05_Qmix B K aw ap kc ka).
Proof.
  intros B K aw ap kc ka HK.
  assert (HFC : Step05_Qww B K aw kc =
      sumN B (fun b => sumN B (fun bp =>
        (kc b * aw b) * (kc bp * aw bp) * K b bp))).
  { unfold Step05_Qww.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros bp Hbp.
    ring. }
  assert (HPP : Step05_Qpp B K ap ka =
      sumN B (fun b => sumN B (fun bp =>
        (ka b * ap b) * (ka bp * ap bp) * K b bp))).
  { unfold Step05_Qpp.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros bp Hbp.
    ring. }
  assert (HWP : Step05_Qwp B K aw ap kc ka =
      sumN B (fun b => sumN B (fun bp =>
        (kc b * aw b) * (ka bp * ap bp) * K b bp))).
  { unfold Step05_Qwp.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros bp Hbp.
    ring. }
  repeat match goal with |- _ /\ _ => split end.
  - exact HFC.
  - exact HPP.
  - exact HWP.
  - unfold Step05_Qtot, Step05_Qmix.
    rewrite HFC, HPP, HWP.
    assert (Hexp :
      sumN B (fun b => sumN B (fun bp =>
        ((kc b * aw b) + (ka b * ap b)) *
        ((kc bp * aw bp) + (ka bp * ap bp)) * K b bp))
      =
      sumN B (fun b => sumN B (fun bp =>
        (kc b * aw b) * (kc bp * aw bp) * K b bp
        + (ka b * ap b) * (ka bp * ap bp) * K b bp
        + (kc b * aw b) * (ka bp * ap bp) * K b bp
        + (ka b * ap b) * (kc bp * aw bp) * K b bp))).
    { apply sumN_ext; intros b Hb.
      apply sumN_ext; intros bp Hbp.
      ring. }
    rewrite Hexp.
    assert (Hsplit :
      sumN B (fun b => sumN B (fun bp =>
        (kc b * aw b) * (kc bp * aw bp) * K b bp
        + (ka b * ap b) * (ka bp * ap bp) * K b bp
        + (kc b * aw b) * (ka bp * ap bp) * K b bp
        + (ka b * ap b) * (kc bp * aw bp) * K b bp))
      =
      (sumN B (fun b => sumN B (fun bp =>
          (kc b * aw b) * (kc bp * aw bp) * K b bp)))
      + (sumN B (fun b => sumN B (fun bp =>
          (ka b * ap b) * (ka bp * ap bp) * K b bp)))
      + (sumN B (fun b => sumN B (fun bp =>
          (kc b * aw b) * (ka bp * ap bp) * K b bp)))
      + (sumN B (fun b => sumN B (fun bp =>
          (ka b * ap b) * (kc bp * aw bp) * K b bp)))).
    { transitivity
        (sumN B (fun b =>
          sumN B (fun bp => (kc b * aw b) * (kc bp * aw bp) * K b bp)
          + sumN B (fun bp => (ka b * ap b) * (ka bp * ap bp) * K b bp)
          + sumN B (fun bp => (kc b * aw b) * (ka bp * ap bp) * K b bp)
          + sumN B (fun bp => (ka b * ap b) * (kc bp * aw bp) * K b bp))).
      { apply sumN_ext; intros b Hb.
        apply Step05_sum4. }
      apply Step05_sum4. }
    rewrite Hsplit.
    assert (Hcross := Step05_cross_sym B K
      (fun b : nat => kc b * aw b)
      (fun b : nat => ka b * ap b) HK).
    rewrite Hcross.
    ring.
Qed.
