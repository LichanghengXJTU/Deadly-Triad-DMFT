From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_A
    (F rho Delta : nat -> R) (b : nat) : R :=
  F b * rho b * Delta b.

Definition Step05_Fw
    (kc : R) (F rho Delta : nat -> R) (b : nat) : R :=
  kc * Step05_A F rho Delta b.

Definition Step05_C
    (sigpi2 : R) (F rho Delta Rval : nat -> R) (b : nat) : R :=
  Step05_A F rho Delta b * Rval b / sigpi2.

Definition Step05_Fpi
    (ka sigpi2 : R) (F rho Delta Rval : nat -> R) (b : nat) : R :=
  ka * Step05_C sigpi2 F rho Delta Rval b.

Definition Step05_Qww
    (B : nat) (F rho Delta : nat -> R) (K : nat -> nat -> R) (kc : R) : R :=
  sumN B (fun b => sumN B (fun d =>
    Step05_Fw kc F rho Delta b * Step05_Fw kc F rho Delta d * K b d))
  / (INR B * INR B).

Definition Step05_Qbase
    (B : nat) (F rho Delta : nat -> R) (K : nat -> nat -> R) : R :=
  sumN B (fun b => sumN B (fun d =>
    Step05_A F rho Delta b * Step05_A F rho Delta d * K b d)).

Definition Step05_Qpp
    (B : nat) (F rho Delta Rval : nat -> R) (K : nat -> nat -> R)
    (ka sigpi2 : R) : R :=
  sumN B (fun b => sumN B (fun d =>
    Step05_Fpi ka sigpi2 F rho Delta Rval b *
    Step05_Fpi ka sigpi2 F rho Delta Rval d * K b d))
  / (INR B * INR B).

Definition Step05_Qpp_base
    (B : nat) (F rho Delta Rval : nat -> R) (K : nat -> nat -> R)
    (sigpi2 : R) : R :=
  sumN B (fun b => sumN B (fun d =>
    Step05_C sigpi2 F rho Delta Rval b *
    Step05_C sigpi2 F rho Delta Rval d * K b d)).

Definition Step05_Qwp
    (B : nat) (F rho Delta Rval : nat -> R) (K : nat -> nat -> R)
    (kc ka sigpi2 : R) : R :=
  sumN B (fun b => sumN B (fun d =>
    Step05_Fw kc F rho Delta b *
    Step05_Fpi ka sigpi2 F rho Delta Rval d * K b d))
  / (INR B * INR B).

Definition Step05_Qwp_base
    (B : nat) (F rho Delta Rval : nat -> R) (K : nat -> nat -> R)
    (sigpi2 : R) : R :=
  sumN B (fun b => sumN B (fun d =>
    Step05_A F rho Delta b *
    Step05_C sigpi2 F rho Delta Rval d * K b d)).

Definition Step05_Qtot
    (B : nat) (F rho Delta Rval : nat -> R) (K : nat -> nat -> R)
    (kc ka sigpi2 : R) : R :=
  Step05_Qww B F rho Delta K kc
  + 2 * Step05_Qwp B F rho Delta Rval K kc ka sigpi2
  + Step05_Qpp B F rho Delta Rval K ka sigpi2.

Theorem v0101_ngq_step05_trace_Q_parameters :
  forall (B : nat) (HBnz : INR B * INR B <> 0)
         (F rho Delta Rval : nat -> R)
         (K : nat -> nat -> R)
         (kc ka sigpi2 : R),
    Step05_Qww B F rho Delta K kc =
      (kc ^ 2 * Step05_Qbase B F rho Delta K) / (INR B * INR B)
    /\ Step05_Qpp B F rho Delta Rval K ka sigpi2 =
      (ka ^ 2 * Step05_Qpp_base B F rho Delta Rval K sigpi2)
      / (INR B * INR B)
    /\ Step05_Qwp B F rho Delta Rval K kc ka sigpi2 =
      ((kc * ka) * Step05_Qwp_base B F rho Delta Rval K sigpi2)
      / (INR B * INR B)
    /\ Step05_Qtot B F rho Delta Rval K kc ka sigpi2 =
      ((kc ^ 2 * Step05_Qbase B F rho Delta K)
       + 2 * ((kc * ka) * Step05_Qwp_base B F rho Delta Rval K sigpi2)
       + ka ^ 2 * Step05_Qpp_base B F rho Delta Rval K sigpi2)
      / (INR B * INR B).
Proof.
  intros B HBnz F rho Delta Rval K kc ka sigpi2.

  assert (Hww : Step05_Qww B F rho Delta K kc =
      (kc ^ 2 * Step05_Qbase B F rho Delta K) / (INR B * INR B)).
  { unfold Step05_Qww, Step05_Qbase.
    assert (Hinner : forall b : nat,
      sumN B (fun d : nat =>
        Step05_Fw kc F rho Delta b * Step05_Fw kc F rho Delta d * K b d)
      = kc * (kc * sumN B (fun d : nat =>
          Step05_A F rho Delta b * Step05_A F rho Delta d * K b d))).
    { intro b.
      transitivity (sumN B (fun d : nat =>
        kc * (kc * (Step05_A F rho Delta b *
                    Step05_A F rho Delta d * K b d)))).
      - apply sumN_ext; intros d Hd. unfold Step05_Fw. ring.
      - rewrite sumN_scale_l. rewrite sumN_scale_l. reflexivity. }
    assert (Hnum :
      sumN B (fun b : nat => sumN B (fun d : nat =>
        Step05_Fw kc F rho Delta b * Step05_Fw kc F rho Delta d * K b d))
      = kc ^ 2 * sumN B (fun b : nat => sumN B (fun d : nat =>
          Step05_A F rho Delta b * Step05_A F rho Delta d * K b d))).
    { transitivity (sumN B (fun b : nat =>
          kc * (kc * sumN B (fun d : nat =>
            Step05_A F rho Delta b * Step05_A F rho Delta d * K b d)))).
      - apply sumN_ext; intros b Hb. apply Hinner.
      - transitivity (sumN B (fun b : nat =>
            (kc * kc) * sumN B (fun d : nat =>
              Step05_A F rho Delta b * Step05_A F rho Delta d * K b d))).
        + apply sumN_ext; intros b Hb. ring.
        + rewrite sumN_scale_l. ring. }
    rewrite Hnum. reflexivity. }

  assert (Hpp : Step05_Qpp B F rho Delta Rval K ka sigpi2 =
      (ka ^ 2 * Step05_Qpp_base B F rho Delta Rval K sigpi2)
      / (INR B * INR B)).
  { unfold Step05_Qpp, Step05_Qpp_base.
    assert (Hinner : forall b : nat,
      sumN B (fun d : nat =>
        Step05_Fpi ka sigpi2 F rho Delta Rval b *
        Step05_Fpi ka sigpi2 F rho Delta Rval d * K b d)
      = ka * (ka * sumN B (fun d : nat =>
          Step05_C sigpi2 F rho Delta Rval b *
          Step05_C sigpi2 F rho Delta Rval d * K b d))).
    { intro b.
      transitivity (sumN B (fun d : nat =>
        ka * (ka * (Step05_C sigpi2 F rho Delta Rval b *
                    Step05_C sigpi2 F rho Delta Rval d * K b d)))).
      - apply sumN_ext; intros d Hd. unfold Step05_Fpi. ring.
      - rewrite sumN_scale_l. rewrite sumN_scale_l. reflexivity. }
    assert (Hnum :
      sumN B (fun b : nat => sumN B (fun d : nat =>
        Step05_Fpi ka sigpi2 F rho Delta Rval b *
        Step05_Fpi ka sigpi2 F rho Delta Rval d * K b d))
      = ka ^ 2 * sumN B (fun b : nat => sumN B (fun d : nat =>
          Step05_C sigpi2 F rho Delta Rval b *
          Step05_C sigpi2 F rho Delta Rval d * K b d))).
    { transitivity (sumN B (fun b : nat =>
          ka * (ka * sumN B (fun d : nat =>
            Step05_C sigpi2 F rho Delta Rval b *
            Step05_C sigpi2 F rho Delta Rval d * K b d)))).
      - apply sumN_ext; intros b Hb. apply Hinner.
      - transitivity (sumN B (fun b : nat =>
            (ka * ka) * sumN B (fun d : nat =>
              Step05_C sigpi2 F rho Delta Rval b *
              Step05_C sigpi2 F rho Delta Rval d * K b d))).
        + apply sumN_ext; intros b Hb. ring.
        + rewrite sumN_scale_l. ring. }
    rewrite Hnum. reflexivity. }

  assert (Hwp : Step05_Qwp B F rho Delta Rval K kc ka sigpi2 =
      ((kc * ka) * Step05_Qwp_base B F rho Delta Rval K sigpi2)
      / (INR B * INR B)).
  { unfold Step05_Qwp, Step05_Qwp_base.
    assert (Hinner : forall b : nat,
      sumN B (fun d : nat =>
        Step05_Fw kc F rho Delta b *
        Step05_Fpi ka sigpi2 F rho Delta Rval d * K b d)
      = (kc * ka) * sumN B (fun d : nat =>
          Step05_A F rho Delta b *
          Step05_C sigpi2 F rho Delta Rval d * K b d)).
    { intro b.
      transitivity (sumN B (fun d : nat =>
        (kc * ka) * (Step05_A F rho Delta b *
                     Step05_C sigpi2 F rho Delta Rval d * K b d))).
      - apply sumN_ext; intros d Hd. unfold Step05_Fw, Step05_Fpi. ring.
      - rewrite sumN_scale_l. reflexivity. }
    assert (Hnum :
      sumN B (fun b : nat => sumN B (fun d : nat =>
        Step05_Fw kc F rho Delta b *
        Step05_Fpi ka sigpi2 F rho Delta Rval d * K b d))
      = (kc * ka) * sumN B (fun b : nat => sumN B (fun d : nat =>
          Step05_A F rho Delta b *
          Step05_C sigpi2 F rho Delta Rval d * K b d))).
    { transitivity (sumN B (fun b : nat =>
          (kc * ka) * sumN B (fun d : nat =>
            Step05_A F rho Delta b *
            Step05_C sigpi2 F rho Delta Rval d * K b d))).
      - apply sumN_ext; intros b Hb. apply Hinner.
      - rewrite sumN_scale_l. reflexivity. }
    rewrite Hnum. reflexivity. }

  repeat match goal with |- _ /\ _ => split end.
  - exact Hww.
  - exact Hpp.
  - exact Hwp.
  - unfold Step05_Qtot.
    rewrite Hww, Hwp, Hpp.
    field; repeat split; try assumption; try lra; try nra.
Qed.
