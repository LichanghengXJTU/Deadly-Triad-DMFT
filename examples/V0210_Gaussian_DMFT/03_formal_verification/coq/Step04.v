From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_quad_sum (N : nat) (K : nat -> nat -> R) (J : nat -> Vec) : R :=
  sumN 4%nat (fun i => sumN 4%nat (fun j => K i j * dot N (J i) (J j))).

Definition step04_quad_explicit (N : nat) (K : nat -> nat -> R) (J : nat -> Vec) : R :=
    K 0%nat 0%nat * dot N (J 0%nat) (J 0%nat)
  + K 1%nat 1%nat * dot N (J 1%nat) (J 1%nat)
  + K 2%nat 2%nat * dot N (J 2%nat) (J 2%nat)
  + K 3%nat 3%nat * dot N (J 3%nat) (J 3%nat)
  + 2 * K 0%nat 1%nat * dot N (J 0%nat) (J 1%nat)
  + 2 * K 0%nat 2%nat * dot N (J 0%nat) (J 2%nat)
  + 2 * K 0%nat 3%nat * dot N (J 0%nat) (J 3%nat)
  + 2 * K 1%nat 2%nat * dot N (J 1%nat) (J 2%nat)
  + 2 * K 1%nat 3%nat * dot N (J 1%nat) (J 3%nat)
  + 2 * K 2%nat 3%nat * dot N (J 2%nat) (J 3%nat).

Lemma step04_dot_sym : forall (N : nat) (u v : Vec), dot N u v = dot N v u.
Proof.
  intros N u v.
  unfold dot.
  apply sumN_ext.
  intros i Hi.
  ring.
Qed.

Lemma step04_quad_expansion :
  forall (N : nat) (K : nat -> nat -> R) (J : nat -> Vec),
    (forall i j, K i j = K j i) ->
    step04_quad_sum N K J = step04_quad_explicit N K J.
Proof.
  intros N K J HK.
  unfold step04_quad_sum, step04_quad_explicit.
  cbn [sumN].
  rewrite (HK 1%nat 0%nat).
  rewrite (HK 2%nat 0%nat).
  rewrite (HK 3%nat 0%nat).
  rewrite (HK 2%nat 1%nat).
  rewrite (HK 3%nat 1%nat).
  rewrite (HK 3%nat 2%nat).
  rewrite (step04_dot_sym N (J 1%nat) (J 0%nat)).
  rewrite (step04_dot_sym N (J 2%nat) (J 0%nat)).
  rewrite (step04_dot_sym N (J 3%nat) (J 0%nat)).
  rewrite (step04_dot_sym N (J 2%nat) (J 1%nat)).
  rewrite (step04_dot_sym N (J 3%nat) (J 1%nat)).
  rewrite (step04_dot_sym N (J 3%nat) (J 2%nat)).
  ring.
Qed.

Definition step04_quad_sum_two
    (N M : nat)
    (Kphi Kpsi : nat -> nat -> R)
    (Jphi Jpsi : nat -> Vec) : R :=
  step04_quad_sum N Kphi Jphi + step04_quad_sum M Kpsi Jpsi.

Definition step04_quad_explicit_two
    (N M : nat)
    (Kphi Kpsi : nat -> nat -> R)
    (Jphi Jpsi : nat -> Vec) : R :=
  step04_quad_explicit N Kphi Jphi + step04_quad_explicit M Kpsi Jpsi.

Definition step04_S_GA
    (N M : nat)
    (Kphi Kpsi : nat -> nat -> R)
    (Jphi Jpsi : nat -> Vec) : R :=
  - (1 / 2) * step04_quad_sum_two N M Kphi Kpsi Jphi Jpsi.

Definition step04_S_GA_expanded
    (N M : nat)
    (Kphi Kpsi : nat -> nat -> R)
    (Jphi Jpsi : nat -> Vec) : R :=
  - (1 / 2) * step04_quad_explicit_two N M Kphi Kpsi Jphi Jpsi.

Lemma step04_S_GA_expansion :
  forall (N M : nat)
         (Kphi Kpsi : nat -> nat -> R)
         (Jphi Jpsi : nat -> Vec),
    (forall i j, Kphi i j = Kphi j i) ->
    (forall i j, Kpsi i j = Kpsi j i) ->
    step04_S_GA N M Kphi Kpsi Jphi Jpsi =
    step04_S_GA_expanded N M Kphi Kpsi Jphi Jpsi.
Proof.
  intros N M Kphi Kpsi Jphi Jpsi Hphi Hpsi.
  unfold step04_S_GA, step04_S_GA_expanded.
  unfold step04_quad_sum_two, step04_quad_explicit_two.
  rewrite (step04_quad_expansion N Kphi Jphi Hphi).
  rewrite (step04_quad_expansion M Kpsi Jpsi Hpsi).
  reflexivity.
Qed.

Theorem step04_local_blocks :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N M : nat)
         (Kphi Kpsi : nat -> nat -> R)
         (Jphi Jpsi : nat -> Vec),
    (forall i j, Kphi i j = Kphi j i) ->
    (forall i j, Kpsi i j = Kpsi j i) ->
    exp (- (1 / 2) *
           sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)) =
    exp (- (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    step04_S_GA N M Kphi Kpsi Jphi Jpsi =
    step04_S_GA_expanded N M Kphi Kpsi Jphi Jpsi.
Proof.
  intros D K_dim L_mat q N M Kphi Kpsi Jphi Jpsi Hphi Hpsi.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - rewrite (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
    reflexivity.
  - exact (step04_S_GA_expansion N M Kphi Kpsi Jphi Jpsi Hphi Hpsi).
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

Theorem v0210_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N M : nat)
         (Kphi Kpsi : nat -> nat -> R)
         (Jphi Jpsi : nat -> Vec),
    (forall i j, Kphi i j = Kphi j i) ->
    (forall i j, Kpsi i j = Kpsi j i) ->
    exp (- (1 / 2) *
           sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)) =
    exp (- (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    step04_S_GA N M Kphi Kpsi Jphi Jpsi =
    step04_S_GA_expanded N M Kphi Kpsi Jphi Jpsi).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
