From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_kernel_sum (B : nat) (F : nat -> nat -> R) : R :=
  sumN B (fun b => sumN B (fun c => F b c)).

Lemma step05_kernel_sum_ext :
  forall (B : nat) (F G : nat -> nat -> R),
    (forall b c, (b < B)%nat -> (c < B)%nat -> F b c = G b c) ->
    step05_kernel_sum B F = step05_kernel_sum B G.
Proof.
  intros B F G H.
  unfold step05_kernel_sum.
  apply sumN_ext; intros b Hb.
  apply sumN_ext; intros c Hc.
  apply H; assumption.
Qed.

Lemma step05_kernel_sum_scale :
  forall (B : nat) (a : R) (F : nat -> nat -> R),
    step05_kernel_sum B (fun b c => a * F b c) =
    a * step05_kernel_sum B F.
Proof.
  intros B a F.
  unfold step05_kernel_sum.
  transitivity
    (sumN B (fun b => a * sumN B (fun c => F b c))).
  - apply sumN_ext; intros b Hb.
    rewrite sumN_scale_l.
    reflexivity.
  - rewrite sumN_scale_l.
    reflexivity.
Qed.

Definition step05_compact_integrand
  (Kww Knn Kpp K01 K10 Kwp : nat -> nat -> R)
  (L0 L1 Fw Lpi Lmu Fp : Vec)
  (b c : nat) : R :=
    Kww b c * ((L0 b + Fw b) * (L0 c + Fw c))
  + Knn b c * (L1 b * L1 c)
  + Kpp b c * ((Lpi b + Lmu b + Fp b) * (Lpi c + Lmu c + Fp c))
  + K01 b c * ((L0 b + Fw b) * L1 c)
  + K10 b c * (L1 b * (L0 c + Fw c))
  + 2 * (Kwp b c) * ((L0 b + Fw b) * (Lpi c + Lmu c + Fp c)).

Definition step05_grouped_integrand
  (Kww Knn Kpp K01 K10 Kwp : nat -> nat -> R)
  (L0 L1 Fw Lpi Lmu Fp : Vec)
  (b c : nat) : R :=
    (Kww b c * (L0 b * L0 c)
     + Knn b c * (L1 b * L1 c)
     + K01 b c * (L0 b * L1 c)
     + K10 b c * (L1 b * L0 c))
  + Kpp b c * ((Lpi b + Lmu b) * (Lpi c + Lmu c))
  + 2 * (Kwp b c) * (L0 b * (Lpi c + Lmu c))
  + (Kww b c * (Fw b * L0 c + L0 b * Fw c)
     + K01 b c * (Fw b * L1 c)
     + K10 b c * (L1 b * Fw c))
  + Kpp b c * (Fp b * (Lpi c + Lmu c) + (Lpi b + Lmu b) * Fp c)
  + 2 * (Kwp b c) * (Fw b * (Lpi c + Lmu c) + L0 b * Fp c)
  + Kww b c * (Fw b * Fw c)
  + Kpp b c * (Fp b * Fp c)
  + 2 * (Kwp b c) * (Fw b * Fp c).

Definition step05_Qww (B : nat)
  (Kww : nat -> nat -> R) (Fw : Vec) : R :=
  step05_kernel_sum B (fun b c => Kww b c * (Fw b * Fw c)).

Definition step05_Qpp (B : nat)
  (Kpp : nat -> nat -> R) (Fp : Vec) : R :=
  step05_kernel_sum B (fun b c => Kpp b c * (Fp b * Fp c)).

Definition step05_Qwp (B : nat)
  (Kwp : nat -> nat -> R) (Fw Fp : Vec) : R :=
  step05_kernel_sum B (fun b c => Kwp b c * (Fw b * Fp c)).

Definition step05_Scompact (B : nat)
  (Kww Knn Kpp K01 K10 Kwp : nat -> nat -> R)
  (L0 L1 Fw Lpi Lmu Fp : Vec) : R :=
  - (1 / 2) *
    step05_kernel_sum B
      (step05_compact_integrand Kww Knn Kpp K01 K10 Kwp
         L0 L1 Fw Lpi Lmu Fp).

Definition step05_Sgrouped (B : nat)
  (Kww Knn Kpp K01 K10 Kwp : nat -> nat -> R)
  (L0 L1 Fw Lpi Lmu Fp : Vec) : R :=
  - (1 / 2) *
    step05_kernel_sum B
      (step05_grouped_integrand Kww Knn Kpp K01 K10 Kwp
         L0 L1 Fw Lpi Lmu Fp).

Lemma step05_quadratic_Q_scaling :
  forall (B : nat) (Kww Kpp Kwp : nat -> nat -> R)
         (Gw Gp : Vec) (kc ka : R),
    step05_Qww B Kww (fun b => kc * Gw b)
    + 2 * step05_Qwp B Kwp (fun b => kc * Gw b) (fun b => ka * Gp b)
    + step05_Qpp B Kpp (fun b => ka * Gp b)
    = kc ^ 2 * step05_Qww B Kww Gw
      + 2 * (kc * ka) * step05_Qwp B Kwp Gw Gp
      + ka ^ 2 * step05_Qpp B Kpp Gp.
Proof.
  intros B Kww Kpp Kwp Gw Gp kc ka.
  unfold step05_Qww, step05_Qpp, step05_Qwp.
  assert (Hww :
    step05_kernel_sum B
      (fun b c => Kww b c * ((kc * Gw b) * (kc * Gw c))) =
    kc ^ 2 * step05_kernel_sum B
      (fun b c => Kww b c * (Gw b * Gw c))).
  { transitivity
      (step05_kernel_sum B
         (fun b c => kc ^ 2 * (Kww b c * (Gw b * Gw c)))).
    - apply step05_kernel_sum_ext; intros b c Hb Hc.
      ring.
    - apply step05_kernel_sum_scale. }
  assert (Hpp :
    step05_kernel_sum B
      (fun b c => Kpp b c * ((ka * Gp b) * (ka * Gp c))) =
    ka ^ 2 * step05_kernel_sum B
      (fun b c => Kpp b c * (Gp b * Gp c))).
  { transitivity
      (step05_kernel_sum B
         (fun b c => ka ^ 2 * (Kpp b c * (Gp b * Gp c)))).
    - apply step05_kernel_sum_ext; intros b c Hb Hc.
      ring.
    - apply step05_kernel_sum_scale. }
  assert (Hwp :
    step05_kernel_sum B
      (fun b c => Kwp b c * ((kc * Gw b) * (ka * Gp c))) =
    kc * ka * step05_kernel_sum B
      (fun b c => Kwp b c * (Gw b * Gp c))).
  { transitivity
      (step05_kernel_sum B
         (fun b c => (kc * ka) * (Kwp b c * (Gw b * Gp c)))).
    - apply step05_kernel_sum_ext; intros b c Hb Hc.
      ring.
    - apply step05_kernel_sum_scale. }
  rewrite Hww, Hwp, Hpp.
  ring.
Qed.

Theorem v0019_step05_grouped_order_parameters :
  forall (B : nat)
    (Kww Knn Kpp K01 K10 Kwp : nat -> nat -> R)
    (L0 L1 Fw Lpi Lmu Fp Gw Gp : Vec)
    (kc ka : R),
    step05_Scompact B Kww Knn Kpp K01 K10 Kwp
      L0 L1 Fw Lpi Lmu Fp
    = step05_Sgrouped B Kww Knn Kpp K01 K10 Kwp
        L0 L1 Fw Lpi Lmu Fp
    /\
    (step05_Qww B Kww (fun b => kc * Gw b)
     + 2 * step05_Qwp B Kwp (fun b => kc * Gw b) (fun b => ka * Gp b)
     + step05_Qpp B Kpp (fun b => ka * Gp b)
     = kc ^ 2 * step05_Qww B Kww Gw
       + 2 * (kc * ka) * step05_Qwp B Kwp Gw Gp
       + ka ^ 2 * step05_Qpp B Kpp Gp).
Proof.
  intros B Kww Knn Kpp K01 K10 Kwp
         L0 L1 Fw Lpi Lmu Fp Gw Gp kc ka.
  split.
  - unfold step05_Scompact, step05_Sgrouped.
    apply Rmult_eq_compat_l.
    apply step05_kernel_sum_ext; intros b c Hb Hc.
    unfold step05_compact_integrand, step05_grouped_integrand.
    ring.
  - apply step05_quadratic_Q_scaling.
Qed.
