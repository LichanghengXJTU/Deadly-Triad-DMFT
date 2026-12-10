From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
Open Scope R_scope.

Lemma v0032_step11_sumN_div_const :
  forall (n : nat) (f : nat -> R) (c : R),
    sumN n (fun i => f i / c) = sumN n f / c.
Proof.
  intros n f c.
  transitivity (sumN n (fun i => (1 / c) * f i)).
  - apply sumN_ext.
    intros i Hi.
    unfold Rdiv.
    ring.
  - rewrite sumN_scale_l.
    unfold Rdiv.
    ring.
Qed.

Lemma v0032_step11_sum_div_self :
  forall (n : nat) (f : nat -> R),
    sumN n f <> 0 ->
    sumN n (fun i => f i / sumN n f) = 1.
Proof.
  intros n f H.
  rewrite v0032_step11_sumN_div_const.
  unfold Rdiv.
  rewrite (Rinv_r (sumN n f) H).
  reflexivity.
Qed.

Lemma v0032_step11_gram23 :
  forall (Kphi M1 Kpsi M2 : nat -> nat -> R),
    sumN (2%nat) (fun i => sumN (3%nat) (fun j =>
      (sumN (2%nat) (fun k => Kphi i k * M1 k j)) *
      (sumN (3%nat) (fun l => M2 i l * Kpsi j l))))
    =
    sumN (2%nat) (fun i => sumN (3%nat) (fun j =>
      (sumN (3%nat) (fun l =>
        (sumN (2%nat) (fun k => Kphi i k * M1 k l)) * Kpsi l j)) *
      M2 i j)).
Proof.
  intros Kphi M1 Kpsi M2.
  cbn [sumN].
  ring.
Qed.

Theorem v0032_ngq_step11_cramer_quenched_and_gram_isometry :
  forall (Rcard : nat) (Iv : nat -> R) (n : nat) (Tmax T : R)
         (B : nat) (a : nat -> R)
         (Kphi M1 Kpsi M2 : nat -> nat -> R),
    sumN Rcard (fun r => exp (- (T * Iv r))) <> 0 ->
    sumN B a <> 0 ->
    T = Rmin (INR n) Tmax ->
    Tmax = ln (INR Rcard) / Iv (1%nat) ->
    (sumN Rcard
        (fun q => exp (- (T * Iv q)) /
                  sumN Rcard (fun r => exp (- (T * Iv r)))) = 1
     /\ (sumN B (fun b => a b / sumN B a) = 1
     /\ sumN (2%nat) (fun i => sumN (3%nat) (fun j =>
          (sumN (2%nat) (fun k => Kphi i k * M1 k j)) *
          (sumN (3%nat) (fun l => M2 i l * Kpsi j l))))
        =
        sumN (2%nat) (fun i => sumN (3%nat) (fun j =>
          (sumN (3%nat) (fun l =>
            (sumN (2%nat) (fun k => Kphi i k * M1 k l)) * Kpsi l j)) *
          M2 i j)))).
Proof.
  intros Rcard Iv n Tmax T B a Kphi M1 Kpsi M2 Hden HB HT HTmax.
  split.
  - apply (v0032_step11_sum_div_self Rcard
             (fun q => exp (- (T * Iv q))) Hden).
  - split.
    + apply (v0032_step11_sum_div_self B a HB).
    + apply (v0032_step11_gram23 Kphi M1 Kpsi M2).
Qed.
