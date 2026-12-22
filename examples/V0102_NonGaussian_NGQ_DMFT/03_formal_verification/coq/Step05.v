From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step05_mul_neq : forall a b : R, a <> 0 -> b <> 0 -> a * b <> 0.
Proof.
  intros a b Ha Hb H.
  apply Rmult_integral in H.
  destruct H as [H | H]; contradiction.
Qed.

Lemma Step05_sq_neq : forall x : R, x <> 0 -> x ^ 2 <> 0.
Proof.
  intros x Hx H.
  assert (Hxx : x * x = 0).
  { replace (x * x) with (x ^ 2) by ring. exact H. }
  apply Rmult_integral in Hxx.
  destruct Hxx as [Hxx | Hxx]; contradiction.
Qed.

Definition Step05_Fw
    (etaw bR sn : R)
    (ftr rho delta : nat -> R)
    (b : nat) : R :=
  etaw * (ftr b * rho b * delta b) / (bR * sn).

Definition Step05_Fpi
    (etapi bR sm sigpi2 : R)
    (feta rho delta rrew : nat -> R)
    (b : nat) : R :=
  etapi * (feta b * rho b * delta b * rrew b) / (bR * sm * sigpi2).

Definition Step05_Feta
    (etaf bR sm : R)
    (resEta : nat -> R)
    (b : nat) : R :=
  (- etaf) * resEta b / (bR * sm).

Lemma Step05_batch_square_factor :
  forall (B : nat) (c d : R) (a k : nat -> R),
    d <> 0 ->
    sumN B (fun b => (c * a b / d) ^ 2 * k b) =
    (c ^ 2 / d ^ 2) * sumN B (fun b => (a b) ^ 2 * k b).
Proof.
  intros B c d a k Hd.
  pose proof (Step05_sq_neq d Hd) as Hd2.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros b Hb.
  field; repeat split; try assumption; try nra; try lra.
Qed.

Lemma Step05_batch_cross_factor :
  forall (B : nat) (c1 d1 c2 d2 : R) (a1 a2 k : nat -> R),
    d1 <> 0 -> d2 <> 0 ->
    sumN B (fun b => ((c1 * a1 b / d1) * (c2 * a2 b / d2)) * k b) =
    (c1 * c2 / (d1 * d2)) * sumN B (fun b => ((a1 b * a2 b) * k b)).
Proof.
  intros B c1 d1 c2 d2 a1 a2 k Hd1 Hd2.
  pose proof (Step05_mul_neq d1 d2 Hd1 Hd2) as Hd12.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros b Hb.
  field; repeat split; try assumption; try nra; try lra.
Qed.

Theorem v0102_ngq_step05_trace_Q_parameters :
  forall (B : nat) (etaw etapi etaf bR sn sm sigpi2 : R)
         (ftr feta rho delta rrew resEta kww kpp kwp kee kwe kpe : nat -> R),
    bR <> 0 -> sn <> 0 -> sm <> 0 -> sigpi2 <> 0 ->
    sumN B (fun b => (Step05_Fw etaw bR sn ftr rho delta b) ^ 2 * kww b)
      = (etaw ^ 2 / ((bR * sn) ^ 2)) *
        sumN B (fun b => ((ftr b * rho b * delta b) ^ 2) * kww b)
    /\
    sumN B (fun b => (Step05_Fpi etapi bR sm sigpi2 feta rho delta rrew b) ^ 2 * kpp b)
      = (etapi ^ 2 / ((bR * sm * sigpi2) ^ 2)) *
        sumN B (fun b => ((feta b * rho b * delta b * rrew b) ^ 2) * kpp b)
    /\
    sumN B (fun b =>
      Step05_Fw etaw bR sn ftr rho delta b *
      Step05_Fpi etapi bR sm sigpi2 feta rho delta rrew b * kwp b)
      = (etaw * etapi / ((bR * sn) * (bR * sm * sigpi2))) *
        sumN B (fun b =>
          ((ftr b * rho b * delta b) *
           (feta b * rho b * delta b * rrew b)) * kwp b)
    /\
    sumN B (fun b => (Step05_Feta etaf bR sm resEta b) ^ 2 * kee b)
      = (etaf ^ 2 / ((bR * sm) ^ 2)) *
        sumN B (fun b => ((resEta b) ^ 2) * kee b)
    /\
    sumN B (fun b =>
      Step05_Fw etaw bR sn ftr rho delta b *
      Step05_Feta etaf bR sm resEta b * kwe b)
      = (- (etaw * etaf) / ((bR * sn) * (bR * sm))) *
        sumN B (fun b =>
          ((ftr b * rho b * delta b) * resEta b) * kwe b)
    /\
    sumN B (fun b =>
      Step05_Fpi etapi bR sm sigpi2 feta rho delta rrew b *
      Step05_Feta etaf bR sm resEta b * kpe b)
      = (- (etapi * etaf) / ((bR * sm * sigpi2) * (bR * sm))) *
        sumN B (fun b =>
          ((feta b * rho b * delta b * rrew b) * resEta b) * kpe b).
Proof.
  intros B etaw etapi etaf bR sn sm sigpi2
         ftr feta rho delta rrew resEta
         kww kpp kwp kee kwe kpe
         HbR Hsn Hsm Hsig.
  assert (HdN : bR * sn <> 0)
    by (apply Step05_mul_neq; assumption).
  assert (HdM : bR * sm <> 0)
    by (apply Step05_mul_neq; assumption).
  assert (HdMpi : bR * sm * sigpi2 <> 0)
    by (apply Step05_mul_neq; [exact HdM | exact Hsig]).
  repeat match goal with |- _ /\ _ => split end.
  - unfold Step05_Fw.
    rewrite (Step05_batch_square_factor B etaw (bR * sn)
      (fun b => ftr b * rho b * delta b) kww HdN).
    reflexivity.
  - unfold Step05_Fpi.
    rewrite (Step05_batch_square_factor B etapi (bR * sm * sigpi2)
      (fun b => feta b * rho b * delta b * rrew b) kpp HdMpi).
    reflexivity.
  - unfold Step05_Fw, Step05_Fpi.
    rewrite (Step05_batch_cross_factor B etaw (bR * sn)
      etapi (bR * sm * sigpi2)
      (fun b => ftr b * rho b * delta b)
      (fun b => feta b * rho b * delta b * rrew b)
      kwp HdN HdMpi).
    reflexivity.
  - unfold Step05_Feta.
    rewrite (Step05_batch_square_factor B (- etaf) (bR * sm)
      resEta kee HdM).
    replace ((- etaf) ^ 2) with (etaf ^ 2) by ring.
    reflexivity.
  - unfold Step05_Fw, Step05_Feta.
    rewrite (Step05_batch_cross_factor B etaw (bR * sn)
      (- etaf) (bR * sm)
      (fun b => ftr b * rho b * delta b)
      resEta kwe HdN HdM).
    replace (etaw * (- etaf)) with (- (etaw * etaf)) by ring.
    reflexivity.
  - unfold Step05_Fpi, Step05_Feta.
    rewrite (Step05_batch_cross_factor B etapi (bR * sm * sigpi2)
      (- etaf) (bR * sm)
      (fun b => feta b * rho b * delta b * rrew b)
      resEta kpe HdMpi HdM).
    replace (etapi * (- etaf)) with (- (etapi * etaf)) by ring.
    reflexivity.
Qed.
