From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_quad4 (K : nat -> nat -> R) (J : nat -> R) : R :=
  sumN 4%nat (fun s => sumN 4%nat (fun t => K s t * (J s * J t))).

Definition step04_quad4_explicit (K : nat -> nat -> R) (J : nat -> R) : R :=
    K 0%nat 0%nat * (J 0%nat * J 0%nat)
  + K 1%nat 1%nat * (J 1%nat * J 1%nat)
  + K 2%nat 2%nat * (J 2%nat * J 2%nat)
  + K 3%nat 3%nat * (J 3%nat * J 3%nat)
  + 2 * (K 0%nat 1%nat * (J 0%nat * J 1%nat))
  + 2 * (K 0%nat 2%nat * (J 0%nat * J 2%nat))
  + 2 * (K 0%nat 3%nat * (J 0%nat * J 3%nat))
  + 2 * (K 1%nat 2%nat * (J 1%nat * J 2%nat))
  + 2 * (K 1%nat 3%nat * (J 1%nat * J 3%nat))
  + 2 * (K 2%nat 3%nat * (J 2%nat * J 3%nat)).

Lemma step04_quad4_expand :
  forall (K : nat -> nat -> R) (J : nat -> R),
    (forall a b : nat, K a b = K b a) ->
    step04_quad4 K J = step04_quad4_explicit K J.
Proof.
  intros K J HK.
  assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat).
  { apply HK. }
  assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat).
  { apply HK. }
  assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat).
  { apply HK. }
  assert (H30 : K 3%nat 0%nat = K 0%nat 3%nat).
  { apply HK. }
  assert (H31 : K 3%nat 1%nat = K 1%nat 3%nat).
  { apply HK. }
  assert (H32 : K 3%nat 2%nat = K 2%nat 3%nat).
  { apply HK. }
  unfold step04_quad4, step04_quad4_explicit.
  cbn [sumN].
  rewrite H10, H20, H21, H30, H31, H32.
  ring.
Qed.

Lemma step04_dot_kernel_reorder :
  forall (S N : nat) (K : nat -> nat -> R) (A : nat -> Vec),
    sumN S (fun s => sumN S (fun t => K s t * dot N (A s) (A t))) =
    sumN N (fun j => sumN S (fun s => sumN S (fun t => K s t * (A s j * A t j)))).
Proof.
  intros S N K A.
  transitivity
    (sumN S (fun s => sumN S (fun t => sumN N (fun j => K s t * (A s j * A t j))))).
  - apply sumN_ext.
    intros s Hs.
    apply sumN_ext.
    intros t Ht.
    unfold dot.
    symmetry.
    apply sumN_scale_l.
  - transitivity
      (sumN S (fun s => sumN N (fun j => sumN S (fun t => K s t * (A s j * A t j))))).
    + apply sumN_ext.
      intros s Hs.
      apply sumN_comm.
    + apply sumN_comm.
Qed.

Lemma step04_dot_comm :
  forall (n : nat) (u v : Vec), dot n u v = dot n v u.
Proof.
  intros n u v.
  unfold dot.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Definition step04_GA_compact
    (S Nphi Npsi : nat)
    (Kphi Kpsi : nat -> nat -> R)
    (Aphi Apsi : nat -> Vec) : R :=
  - (1 / 2) *
    (sumN S (fun s => sumN S (fun t => Kphi s t * dot Nphi (Aphi s) (Aphi t)))
     + sumN S (fun s => sumN S (fun t => Kpsi s t * dot Npsi (Apsi s) (Apsi t)))).

Definition step04_GA_expanded
    (S Nphi Npsi : nat)
    (Kphi Kpsi : nat -> nat -> R)
    (Aphi Apsi : nat -> Vec) : R :=
  - (1 / 2) *
    (sumN Nphi (fun j => sumN S (fun s => sumN S (fun t => Kphi s t * (Aphi s j * Aphi t j))))
     + sumN Npsi (fun j => sumN S (fun s => sumN S (fun t => Kpsi s t * (Apsi s j * Apsi t j))))).

Lemma step04_GA_contraction :
  forall (S Nphi Npsi : nat)
         (Kphi Kpsi : nat -> nat -> R)
         (Aphi Apsi : nat -> Vec),
    step04_GA_compact S Nphi Npsi Kphi Kpsi Aphi Apsi =
    step04_GA_expanded S Nphi Npsi Kphi Kpsi Aphi Apsi.
Proof.
  intros S Nphi Npsi Kphi Kpsi Aphi Apsi.
  unfold step04_GA_compact, step04_GA_expanded.
  rewrite (step04_dot_kernel_reorder S Nphi Kphi Aphi).
  rewrite (step04_dot_kernel_reorder S Npsi Kpsi Apsi).
  reflexivity.
Qed.

Definition step04_feature_kernel
    (N : nat) (x : nat -> R) (u : nat -> Vec)
    (s t : nat) : R :=
  1 + x s * x t + dot (Nat.sub N 2%nat) (u s) (u t) / INR (Nat.sub N 2%nat).

Lemma step04_feature_kernel_sym :
  forall (N : nat) (x : nat -> R) (u : nat -> Vec) (s t : nat),
    step04_feature_kernel N x u s t = step04_feature_kernel N x u t s.
Proof.
  intros N x u s t.
  assert (Hx : x s * x t = x t * x s) by ring.
  assert (Hu : dot (Nat.sub N 2%nat) (u s) (u t) =
               dot (Nat.sub N 2%nat) (u t) (u s)) by apply step04_dot_comm.
  unfold step04_feature_kernel.
  rewrite Hx, Hu.
  reflexivity.
Qed.

Theorem step04_local_blocks :
  forall (S Nphi Npsi : nat)
         (Kphi Kpsi : nat -> nat -> R)
         (Aphi Apsi : nat -> Vec)
         (K4 : nat -> nat -> R)
         (J4 : nat -> R),
    (forall a b : nat, K4 a b = K4 b a) ->
    (step04_GA_compact S Nphi Npsi Kphi Kpsi Aphi Apsi =
     step04_GA_expanded S Nphi Npsi Kphi Kpsi Aphi Apsi)
    /\
    (- (1 / 2) * step04_quad4 K4 J4 =
     - (1 / 2) * step04_quad4_explicit K4 J4)
    /\
    (forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
       - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2%nat)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (forall (N : nat) (x : nat -> R) (u : nat -> Vec) (s t : nat),
       step04_feature_kernel N x u s t =
       step04_feature_kernel N x u t s).
Proof.
  intros S Nphi Npsi Kphi Kpsi Aphi Apsi K4 J4 HK4.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply step04_GA_contraction.
  - rewrite (step04_quad4_expand K4 J4 HK4).
    reflexivity.
  - exact eq08_gaussian_factor_quadratic_identity.
  - exact step04_feature_kernel_sym.
Qed.

(* For fixed real Step03 currents, p enumerates all visited state slots.
   Standard normal factors contribute -t^2/2 to the log characteristic
   function. K is the Gram of the normalized rows L for one role.
   Shared state slots can have identical rows. *)
Definition step04_cfLog (P W Rk : nat) (L J : Mat) : R :=
  sumN W (fun i => - (1/2) *
    sumN Rk (fun k => (sumN P (fun p => L p k * J p i))^2)).

Definition step04_contract (P W : nat) (K J : Mat) : R :=
  sumN P (fun p => sumN P (fun q => K p q * dot W (J p) (J q))).

Lemma step04_role (P W Rk : nat) (L J : Mat) :
  step04_cfLog P W Rk L J = - (1/2) * step04_contract P W (mat_mul_gram P Rk L) J.
Proof.
  unfold step04_cfLog.
  transitivity (sumN W (fun i =>
    - (1/2) * quad_form P (mat_mul_gram P Rk L) (fun p => J p i))).
  - apply sumN_ext. intros i _.
    exact (eq08_gaussian_factor_quadratic_identity P Rk L (fun p => J p i)).
  - rewrite sumN_scale_l. f_equal.
    unfold quad_form, step04_contract. rewrite sumN_comm.
    apply sumN_ext. intros p _. rewrite sumN_comm.
    apply sumN_ext. intros q _. unfold dot. rewrite <- sumN_scale_l.
    apply sumN_ext. intros i _. ring.
Qed.

(* Deterministic columns 1 and x come first, followed by the already
   normalized residual table. No state-delta replacement is made. *)
Lemma step04_leading (P Rk p q : nat) (L : Mat) (x : Vec)
    (one : forall s, L s 0%nat = 1) (coord : forall s, L s 1%nat = x s) :
  mat_mul_gram P (S (S Rk)) L p q =
    1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k))).
Proof.
  unfold mat_mul_gram. induction Rk as [|k ih].
  - cbn [sumN]. rewrite !one, !coord. ring.
  - change (sumN (S (S k)) (fun j => L p j * L q j) +
             L p (S (S k)) * L q (S (S k)) =
             1 + x p * x q + (sumN k (fun j => L p (S (S j)) * L q (S (S j))) +
             L p (S (S k)) * L q (S (S k)))).
    rewrite ih. ring.
Qed.

Theorem v0202_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (S Nphi Npsi : nat)
         (Kphi Kpsi : nat -> nat -> R)
         (Aphi Apsi : nat -> Vec)
         (K4 : nat -> nat -> R)
         (J4 : nat -> R),
    (forall a b : nat, K4 a b = K4 b a) ->
    (step04_GA_compact S Nphi Npsi Kphi Kpsi Aphi Apsi =
     step04_GA_expanded S Nphi Npsi Kphi Kpsi Aphi Apsi)
    /\
    (- (1 / 2) * step04_quad4 K4 J4 =
     - (1 / 2) * step04_quad4_explicit K4 J4)
    /\
    (forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
       - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2%nat)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (forall (N : nat) (x : nat -> R) (u : nat -> Vec) (s t : nat),
       step04_feature_kernel N x u s t =
       step04_feature_kernel N x u t s)).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
