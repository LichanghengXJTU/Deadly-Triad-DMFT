From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_vsum (P : nat) (A : nat -> Vec) : Vec :=
  fun j => sumN P (fun p => A p j).

Definition Step04_vwsum (P : nat) (x : nat -> R) (A : nat -> Vec) : Vec :=
  fun j => sumN P (fun p => x p * A p j).

Definition Step04_kernel_quad (N P : nat) (K : nat -> nat -> R)
  (A : nat -> Vec) : R :=
  sumN P (fun p =>
    sumN P (fun q => K p q * dot N (A p) (A q))).

Definition Step04_GA_action (S_kin Qphi Qpsi : R) : R :=
  S_kin - (1 / 2) * (Qphi + Qpsi).

Lemma Step04_kernel_quad_const :
  forall (N P : nat) (A : nat -> Vec),
    Step04_kernel_quad N P (fun _ _ => (1 : R)) A =
    dot N (Step04_vsum P A) (Step04_vsum P A).
Proof.
  intros N P A.
  unfold Step04_kernel_quad, dot, Step04_vsum.
  transitivity
    (sumN P (fun p => sumN N (fun j => sumN P (fun q => A p j * A q j)))).
  - apply sumN_ext. intros p Hp.
    transitivity
      (sumN P (fun q => sumN N (fun j => A p j * A q j))).
    + apply sumN_ext. intros q Hq.
      apply Rmult_1_l.
    + exact (sumN_comm P N (fun q j => A p j * A q j)).
  - transitivity
      (sumN P (fun p =>
         sumN N (fun j => A p j * sumN P (fun q => A q j)))).
    + apply sumN_ext. intros p Hp.
      apply sumN_ext. intros j Hj.
      apply sumN_scale_l.
    + transitivity
        (sumN N (fun j =>
           sumN P (fun p => A p j * sumN P (fun q => A q j)))).
      * exact (sumN_comm P N
          (fun p j => A p j * sumN P (fun q => A q j))).
      * apply sumN_ext. intros j Hj.
        apply sumN_scale_r.
Qed.

Lemma Step04_kernel_quad_weighted :
  forall (N P : nat) (A : nat -> Vec) (x : nat -> R),
    Step04_kernel_quad N P (fun p q => x p * x q) A =
    dot N (Step04_vwsum P x A) (Step04_vwsum P x A).
Proof.
  intros N P A x.
  unfold Step04_kernel_quad, dot, Step04_vwsum.
  transitivity
    (sumN P (fun p =>
       sumN P (fun q =>
         sumN N (fun j => (x p * A p j) * (x q * A q j))))).
  - apply sumN_ext. intros p Hp.
    apply sumN_ext. intros q Hq.
    transitivity
      (sumN N (fun j => (x p * x q) * (A p j * A q j))).
    + symmetry. apply sumN_scale_l.
    + apply sumN_ext. intros j Hj. ring.
  - transitivity
      (sumN P (fun p =>
         sumN N (fun j =>
           sumN P (fun q => (x p * A p j) * (x q * A q j))))).
    + apply sumN_ext. intros p Hp.
      exact (sumN_comm P N
        (fun q j => (x p * A p j) * (x q * A q j))).
    + transitivity
        (sumN P (fun p =>
           sumN N (fun j =>
             (x p * A p j) * sumN P (fun q => x q * A q j)))).
      * apply sumN_ext. intros p Hp.
        apply sumN_ext. intros j Hj.
        apply sumN_scale_l.
      * transitivity
          (sumN N (fun j =>
             sumN P (fun p =>
               (x p * A p j) * sumN P (fun q => x q * A q j)))).
        -- exact (sumN_comm P N
             (fun p j => (x p * A p j) * sumN P (fun q => x q * A q j))).
        -- apply sumN_ext. intros j Hj.
           apply sumN_scale_r.
Qed.

Lemma Step04_kernel_quad_add :
  forall (N P : nat) (A : nat -> Vec) (K1 K2 : nat -> nat -> R),
    Step04_kernel_quad N P (fun p q => K1 p q + K2 p q) A =
    Step04_kernel_quad N P K1 A + Step04_kernel_quad N P K2 A.
Proof.
  intros N P A K1 K2.
  unfold Step04_kernel_quad.
  transitivity
    (sumN P (fun p =>
       sumN P (fun q => K1 p q * dot N (A p) (A q)) +
       sumN P (fun q => K2 p q * dot N (A p) (A q)))).
  - apply sumN_ext. intros p Hp.
    transitivity
      (sumN P (fun q =>
         K1 p q * dot N (A p) (A q) +
         K2 p q * dot N (A p) (A q))).
    + apply sumN_ext. intros q Hq. ring.
    + apply sumN_plus.
  - apply sumN_plus.
Qed.

Lemma Step04_kernel_quad_star_decomp :
  forall (N P : nat) (A : nat -> Vec) (x : nat -> R)
         (D : nat -> nat -> R),
    Step04_kernel_quad N P
      (fun p q => (1 : R) + x p * x q + D p q) A =
    dot N (Step04_vsum P A) (Step04_vsum P A) +
    dot N (Step04_vwsum P x A) (Step04_vwsum P x A) +
    Step04_kernel_quad N P D A.
Proof.
  intros N P A x D.
  rewrite (Step04_kernel_quad_add N P A
             (fun p q => (1 : R) + x p * x q) D).
  rewrite (Step04_kernel_quad_add N P A
             (fun _ _ => (1 : R)) (fun p q => x p * x q)).
  rewrite Step04_kernel_quad_const.
  rewrite Step04_kernel_quad_weighted.
  ring.
Qed.

Lemma Step04_GA_gauss_cancel :
  forall S_kin Qphi Qpsi : R,
    exp (Step04_GA_action S_kin Qphi Qpsi) *
      exp ((1 / 2) * (Qphi + Qpsi)) = exp S_kin.
Proof.
  intros S_kin Qphi Qpsi.
  unfold Step04_GA_action.
  rewrite <- exp_plus.
  replace (S_kin - (1 / 2) * (Qphi + Qpsi) +
           (1 / 2) * (Qphi + Qpsi)) with S_kin by (field; lra).
  reflexivity.
Qed.

Theorem v0173_step04_gaussian_bilinear_expansion :
  forall (N P : nat) (Aphi Apsi : nat -> Vec) (x : nat -> R)
         (D : nat -> nat -> R) (S_kin : R),
    (Step04_kernel_quad N P (fun _ _ => (1 : R)) Aphi =
       dot N (Step04_vsum P Aphi) (Step04_vsum P Aphi)) /\
    (Step04_kernel_quad N P (fun p q => x p * x q) Apsi =
       dot N (Step04_vwsum P x Apsi) (Step04_vwsum P x Apsi)) /\
    (Step04_kernel_quad N P
       (fun p q => (1 : R) + x p * x q + D p q) Aphi =
       dot N (Step04_vsum P Aphi) (Step04_vsum P Aphi) +
       dot N (Step04_vwsum P x Aphi) (Step04_vwsum P x Aphi) +
       Step04_kernel_quad N P D Aphi) /\
    (exp (Step04_GA_action S_kin
            (Step04_kernel_quad N P
               (fun p q => (1 : R) + x p * x q + D p q) Aphi)
            (Step04_kernel_quad N P
               (fun p q => (1 : R) + x p * x q + D p q) Apsi)) *
       exp ((1 / 2) *
            (Step04_kernel_quad N P
               (fun p q => (1 : R) + x p * x q + D p q) Aphi +
             Step04_kernel_quad N P
               (fun p q => (1 : R) + x p * x q + D p q) Apsi)) =
       exp S_kin).
Proof.
  intros N P Aphi Apsi x D S_kin.
  repeat match goal with |- _ /\ _ => split end.
  - apply Step04_kernel_quad_const.
  - apply Step04_kernel_quad_weighted.
  - apply Step04_kernel_quad_star_decomp.
  - apply Step04_GA_gauss_cancel.
Qed.
