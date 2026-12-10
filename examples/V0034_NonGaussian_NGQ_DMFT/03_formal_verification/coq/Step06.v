From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition v0034_a (kc ka sw sa : nat -> R) (i : nat) : R :=
  kc i * sw i + ka i * sa i.

Definition v0034_Hw (kc w : nat -> R) (i : nat) : R :=
  kc i * w i.

Definition v0034_Upi (ka thpi thmu : nat -> R) (i : nat) : R :=
  ka i * (thpi i - thmu i).

Definition v0034_Qww (kc sw : nat -> R) (i : nat) : R :=
  (kc i * sw i) ^ 2.

Definition v0034_Qwpi (kc ka sw sa : nat -> R) (i : nat) : R :=
  (kc i * sw i) * (ka i * sa i).

Definition v0034_Qpipi (ka sa : nat -> R) (i : nat) : R :=
  (ka i * sa i) ^ 2.

Definition v0034_Mid (B : nat) (a H U : nat -> R) : R :=
  sumN B (fun i => (1/2) * (a i) ^ 2 + H i + U i).

Definition v0034_Spair (B : nat) (a H U lam : nat -> R) : R :=
  sumN B (fun i => (1/2) * (a i + lam i) ^ 2 + H i + U i).

Definition v0034_SAC (B : nat) (a lam : nat -> R) : R :=
  sumN B (fun i => - (lam i * a i) - (1/2) * (lam i) ^ 2).

Definition v0034_Straj (B : nat) (pm : nat -> R) : R :=
  sumN B (fun i => - (ln (pm i))).

Definition v0034_SGA (B : nat) (a H U pm : nat -> R) : R :=
  sumN B (fun i => (1/2) * (a i) ^ 2 + H i + U i - (ln (pm i))).

Lemma v0034_norm_decomp :
  forall (kc ka sw sa : nat -> R) (i : nat),
    (v0034_a kc ka sw sa i) ^ 2 =
    v0034_Qww kc sw i +
    2 * v0034_Qwpi kc ka sw sa i +
    v0034_Qpipi ka sa i.
Proof.
  intros kc ka sw sa i.
  unfold v0034_a, v0034_Qww, v0034_Qwpi, v0034_Qpipi.
  ring.
Qed.

Lemma v0034_weighted_norm_split :
  forall (kc ka sw sa : nat -> R) (i : nat),
    (1/2) * (v0034_a kc ka sw sa i) ^ 2 =
    (1/2) *
      (v0034_Qww kc sw i +
       2 * v0034_Qwpi kc ka sw sa i +
       v0034_Qpipi ka sa i).
Proof.
  intros kc ka sw sa i.
  rewrite v0034_norm_decomp.
  reflexivity.
Qed.

Lemma v0034_add_neg :
  forall X T : R, X + (- T) = X - T.
Proof.
  intros X T.
  ring.
Qed.

Lemma v0034_pair_ac_split :
  forall (B : nat) (a H U lam : nat -> R),
    v0034_Spair B a H U lam + v0034_SAC B a lam =
    v0034_Mid B a H U.
Proof.
  intros B a H U lam.
  unfold v0034_Spair, v0034_SAC, v0034_Mid.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros i Hi.
  field; lra.
Qed.

Lemma v0034_mid_traj_SGA :
  forall (B : nat) (a H U pm : nat -> R),
    v0034_Mid B a H U + v0034_Straj B pm =
    v0034_SGA B a H U pm.
Proof.
  intros B a H U pm.
  unfold v0034_Mid, v0034_Straj, v0034_SGA.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros i Hi.
  apply v0034_add_neg.
Qed.

Theorem v0034_ngq_step06_weighted_macro_split :
  forall (B : nat)
         (kc ka sw sa w thpi thmu lam pm : nat -> R),
    (forall i : nat,
      (1/2) * (v0034_a kc ka sw sa i) ^ 2 =
      (1/2) *
        (v0034_Qww kc sw i +
         2 * v0034_Qwpi kc ka sw sa i +
         v0034_Qpipi ka sa i)) /\
    v0034_Spair B
      (v0034_a kc ka sw sa)
      (v0034_Hw kc w)
      (v0034_Upi ka thpi thmu) lam +
    v0034_SAC B (v0034_a kc ka sw sa) lam =
    v0034_Mid B
      (v0034_a kc ka sw sa)
      (v0034_Hw kc w)
      (v0034_Upi ka thpi thmu) /\
    v0034_Spair B
      (v0034_a kc ka sw sa)
      (v0034_Hw kc w)
      (v0034_Upi ka thpi thmu) lam +
    v0034_SAC B (v0034_a kc ka sw sa) lam +
    v0034_Straj B pm =
    v0034_SGA B
      (v0034_a kc ka sw sa)
      (v0034_Hw kc w)
      (v0034_Upi ka thpi thmu) pm.
Proof.
  intros B kc ka sw sa w thpi thmu lam pm.
  repeat split.
  - intros i.
    apply v0034_weighted_norm_split.
  - apply v0034_pair_ac_split.
  - rewrite v0034_pair_ac_split.
    apply v0034_mid_traj_SGA.
Qed.
