From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_K (r r' : nat) : R :=
  match r with
  | O => match r' with O => 1%R | S O => 1%R | _ => 0%R end
  | S O => match r' with O => 1%R | S O => 1%R | _ => 0%R end
  | S (S O) => match r' with S (S O) => 1%R | _ => 0%R end
  | _ => 0%R
  end.

Definition step04_pair_compact
    (Kst : Vec -> Vec -> R)
    (v : nat -> nat -> nat -> Vec)
    (q : nat -> nat -> nat -> R)
    (n b m c : nat) : R :=
  sumN 3%nat (fun r =>
    sumN 3%nat (fun r' =>
      step04_K r r' * Kst (v n b r) (v m c r') * q n b r * q m c r')).

Definition step04_pair_expanded
    (Kst : Vec -> Vec -> R)
    (v : nat -> nat -> nat -> Vec)
    (q : nat -> nat -> nat -> R)
    (n b m c : nat) : R :=
  Kst (v n b 0%nat) (v m c 0%nat) * q n b 0%nat * q m c 0%nat
  + Kst (v n b 0%nat) (v m c 1%nat) * q n b 0%nat * q m c 1%nat
  + Kst (v n b 1%nat) (v m c 0%nat) * q n b 1%nat * q m c 0%nat
  + Kst (v n b 1%nat) (v m c 1%nat) * q n b 1%nat * q m c 1%nat
  + Kst (v n b 2%nat) (v m c 2%nat) * q n b 2%nat * q m c 2%nat.

Definition step04_compact_sum
    (L B : nat)
    (Kst : Vec -> Vec -> R)
    (v : nat -> nat -> nat -> Vec)
    (q : nat -> nat -> nat -> R) : R :=
  sumN L (fun n =>
    sumN B (fun b =>
      sumN L (fun m =>
        sumN B (fun c =>
          step04_pair_compact Kst v q n b m c)))).

Definition step04_expanded_sum
    (L B : nat)
    (Kst : Vec -> Vec -> R)
    (v : nat -> nat -> nat -> Vec)
    (q : nat -> nat -> nat -> R) : R :=
  sumN L (fun n =>
    sumN B (fun b =>
      sumN L (fun m =>
        sumN B (fun c =>
          step04_pair_expanded Kst v q n b m c)))).

Definition step04_S_compact
    (L B : nat)
    (Kst : Vec -> Vec -> R)
    (v : nat -> nat -> nat -> Vec)
    (q : nat -> nat -> nat -> R) : R :=
  - (1 / 2) * step04_compact_sum L B Kst v q.

Definition step04_S_expanded
    (L B : nat)
    (Kst : Vec -> Vec -> R)
    (v : nat -> nat -> nat -> Vec)
    (q : nat -> nat -> nat -> R) : R :=
  - (1 / 2) * step04_expanded_sum L B Kst v q.

Lemma step04_pair_eq :
  forall (Kst : Vec -> Vec -> R)
         (v : nat -> nat -> nat -> Vec)
         (q : nat -> nat -> nat -> R)
         (n b m c : nat),
    step04_pair_compact Kst v q n b m c =
    step04_pair_expanded Kst v q n b m c.
Proof.
  intros Kst v q n b m c.
  unfold step04_pair_compact, step04_pair_expanded.
  simpl.
  ring.
Qed.

Lemma step04_compact_sum_eq :
  forall (L B : nat)
         (Kst : Vec -> Vec -> R)
         (v : nat -> nat -> nat -> Vec)
         (q : nat -> nat -> nat -> R),
    step04_compact_sum L B Kst v q =
    step04_expanded_sum L B Kst v q.
Proof.
  intros L B Kst v q.
  unfold step04_compact_sum, step04_expanded_sum.
  apply sumN_ext; intros n Hn.
  apply sumN_ext; intros b Hb.
  apply sumN_ext; intros m Hm.
  apply sumN_ext; intros c Hc.
  apply step04_pair_eq.
Qed.

Theorem v0225_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (qvec : Vec)
         (L B : nat) (Kst : Vec -> Vec -> R)
         (v : nat -> nat -> nat -> Vec)
         (q : nat -> nat -> nat -> R),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * qvec i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) qvec)
    /\
    (step04_S_compact L B Kst v q = step04_S_expanded L B Kst v q).
Proof.
  intros D K_dim L_mat qvec L B Kst v q.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat qvec).
  - unfold step04_S_compact, step04_S_expanded.
    rewrite step04_compact_sum_eq.
    reflexivity.
Qed.
