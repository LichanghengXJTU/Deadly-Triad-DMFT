From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step06_Spair (B : nat)
  (x1 x2 x3 x4 : nat -> R) : R :=
  sumN B (fun b : nat =>
    x1 b * x2 b + x1 b * x3 b + x1 b * x4 b +
    x2 b * x3 b + x2 b * x4 b + x3 b * x4 b).

Definition Step06_SAC (B : nat) (B_r : R)
  (H1 H2 H3 H4 : R) (x1 x2 x3 x4 : nat -> R)
  (L1 L2 L3 L4 : R) : R :=
  (B_r / 2) * (H1 * H1 + H2 * H2 + H3 * H3 + H4 * H4) +
  L1 * (B_r * H1 - sumN B x1) + L2 * (B_r * H2 - sumN B x2) +
  L3 * (B_r * H3 - sumN B x3) + L4 * (B_r * H4 - sumN B x4).

Definition Step06_Straj (B : nat)
  (H1 H2 H3 H4 : R) (x1 x2 x3 x4 : nat -> R) : R :=
  (1 / 2) * sumN B (fun b : nat =>
    (x1 b - H1) * (x1 b - H1) +
    (x2 b - H2) * (x2 b - H2) +
    (x3 b - H3) * (x3 b - H3) +
    (x4 b - H4) * (x4 b - H4)).

Definition Step06_SGA (B : nat)
  (x1 x2 x3 x4 : nat -> R) : R :=
  (1 / 2) * sumN B (fun b : nat =>
    (x1 b + x2 b + x3 b + x4 b) *
    (x1 b + x2 b + x3 b + x4 b)).

Lemma Step06_sumN_const : forall (B : nat) (B_r c : R),
  B_r = sumN B (fun _ => 1) ->
  sumN B (fun _ => c) = B_r * c.
Proof.
  intros B B_r c Hone.
  transitivity (sumN B (fun i => c * 1)).
  - apply sumN_ext; intros b Hb; ring.
  - rewrite sumN_scale_l.
    rewrite Hone.
    ring.
Qed.

Lemma Step06_center_sq : forall (B : nat) (B_r H : R) (x : nat -> R),
  B_r = sumN B (fun _ => 1) ->
  B_r * H = sumN B x ->
  sumN B (fun b => (x b - H) * (x b - H))
  = sumN B (fun b => x b * x b) - B_r * (H * H).
Proof.
  intros B B_r H x Hone Hmean.
  assert (Hsq : sumN B (fun _ => H * H) = B_r * (H * H))
    by (apply (Step06_sumN_const B B_r (H * H) Hone)).
  transitivity (sumN B (fun b => (x b * x b - 2 * H * x b) + H * H)).
  - apply sumN_ext; intros b Hb; ring.
  - rewrite sumN_plus, sumN_minus.
    rewrite sumN_scale_l.
    rewrite Hsq.
    rewrite <- Hmean.
    ring.
Qed.

Lemma Step06_four_center_sum :
  forall (B : nat) (B_r H1 H2 H3 H4 : R) (x1 x2 x3 x4 : nat -> R),
    B_r = sumN B (fun _ => 1) ->
    B_r * H1 = sumN B x1 ->
    B_r * H2 = sumN B x2 ->
    B_r * H3 = sumN B x3 ->
    B_r * H4 = sumN B x4 ->
    sumN B (fun b =>
      (x1 b - H1) * (x1 b - H1) +
      (x2 b - H2) * (x2 b - H2) +
      (x3 b - H3) * (x3 b - H3) +
      (x4 b - H4) * (x4 b - H4))
    = (sumN B (fun b => x1 b * x1 b) +
       sumN B (fun b => x2 b * x2 b) +
       sumN B (fun b => x3 b * x3 b) +
       sumN B (fun b => x4 b * x4 b)) -
      B_r * (H1 * H1 + H2 * H2 + H3 * H3 + H4 * H4).
Proof.
  intros B B_r H1 H2 H3 H4 x1 x2 x3 x4 Hone H1s H2s H3s H4s.
  repeat rewrite sumN_plus.
  rewrite (Step06_center_sq B B_r H1 x1 Hone H1s).
  rewrite (Step06_center_sq B B_r H2 x2 Hone H2s).
  rewrite (Step06_center_sq B B_r H3 x3 Hone H3s).
  rewrite (Step06_center_sq B B_r H4 x4 Hone H4s).
  ring.
Qed.

Lemma Step06_square_four_sum :
  forall (B : nat) (x1 x2 x3 x4 : nat -> R),
    sumN B (fun b =>
      (x1 b + x2 b + x3 b + x4 b) *
      (x1 b + x2 b + x3 b + x4 b))
    = (sumN B (fun b => x1 b * x1 b) +
       sumN B (fun b => x2 b * x2 b) +
       sumN B (fun b => x3 b * x3 b) +
       sumN B (fun b => x4 b * x4 b)) +
      2 * Step06_Spair B x1 x2 x3 x4.
Proof.
  intros B x1 x2 x3 x4.
  transitivity (sumN B (fun b =>
    (x1 b * x1 b + x2 b * x2 b + x3 b * x3 b + x4 b * x4 b) +
    2 * (x1 b * x2 b + x1 b * x3 b + x1 b * x4 b +
         x2 b * x3 b + x2 b * x4 b + x3 b * x4 b))).
  - apply sumN_ext; intros b Hb; ring.
  - rewrite sumN_plus.
    rewrite sumN_scale_l.
    unfold Step06_Spair.
    repeat rewrite sumN_plus.
    ring.
Qed.

Theorem v0127_ngq_step06_weighted_macro_split :
  forall (B : nat) (B_r : R) (Hw Hpi Hmu Heta : R)
         (xw xpi xmu xeta : nat -> R)
         (Lamw Lamp Lamm Lame : R)
         (KB : KernelBlocks) (OP : CollectiveOP) (L : ConjugateOP)
         (w_R : Vec) (X Xhat : Param3)
         (yD ytau Fw Fpi Fmu : nat -> R)
         (N M : nat)
         (inv_sN inv_sM gamma kw kpi kmu : R),
    (0 < B)%nat ->
    B_r = sumN B (fun _ => 1) ->
    B_r * Hw = sumN B xw ->
    B_r * Hpi = sumN B xpi ->
    B_r * Hmu = sumN B xmu ->
    B_r * Heta = sumN B xeta ->
    Step06_Spair B xw xpi xmu xeta +
    Step06_SAC B B_r Hw Hpi Hmu Heta xw xpi xmu xeta Lamw Lamp Lamm Lame +
    Step06_Straj B Hw Hpi Hmu Heta xw xpi xmu xeta =
    Step06_SGA B xw xpi xmu xeta.
Proof.
  intros B B_r Hw Hpi Hmu Heta xw xpi xmu xeta
         Lamw Lamp Lamm Lame KB OP L w_R X Xhat
         yD ytau Fw Fpi Fmu N M inv_sN inv_sM gamma kw kpi kmu
         HBpos HBone Hwsum Hpisum Hmusum Hetasum.
  pose proof (eq12_macro_action_three_part_split
    N M B KB inv_sN inv_sM gamma kw kpi kmu
    w_R X Xhat yD ytau Fw Fpi Fmu OP L) as H12.
  unfold Step06_SAC, Step06_Straj, Step06_SGA.
  rewrite <- Hwsum, <- Hpisum, <- Hmusum, <- Hetasum.
  rewrite (Step06_four_center_sum B B_r Hw Hpi Hmu Heta xw xpi xmu xeta
    HBone Hwsum Hpisum Hmusum Hetasum).
  rewrite (Step06_square_four_sum B xw xpi xmu xeta).
  set (S1 := sumN B (fun b => xw b * xw b)).
  set (S2 := sumN B (fun b => xpi b * xpi b)).
  set (S3 := sumN B (fun b => xmu b * xmu b)).
  set (S4 := sumN B (fun b => xeta b * xeta b)).
  set (SP := Step06_Spair B xw xpi xmu xeta).
  set (HSQ := Hw * Hw + Hpi * Hpi + Hmu * Hmu + Heta * Heta).
  field; lra.
Qed.
