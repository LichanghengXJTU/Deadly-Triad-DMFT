From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_param_current (P : Param4) (j : nat) : Vec :=
  fun i : nat =>
    match i with
    | O => p4_w P j
    | S O => p4_pi P j
    | S (S O) => p4_mu P j
    | _ => p4_aux P j
    end.

Definition step04_bilin4 (K : Mat) (q : Vec) : R :=
  sumN 4%nat (fun i : nat =>
    sumN 4%nat (fun j : nat => q i * K i j * q j)).

Definition step04_bilin4_explicit (K : Mat) (q : Vec) : R :=
  K 0%nat 0%nat * q 0%nat ^ 2%nat
  + 2 * K 0%nat 1%nat * q 0%nat * q 1%nat
  + 2 * K 0%nat 2%nat * q 0%nat * q 2%nat
  + 2 * K 0%nat 3%nat * q 0%nat * q 3%nat
  + K 1%nat 1%nat * q 1%nat ^ 2%nat
  + 2 * K 1%nat 2%nat * q 1%nat * q 2%nat
  + 2 * K 1%nat 3%nat * q 1%nat * q 3%nat
  + K 2%nat 2%nat * q 2%nat ^ 2%nat
  + 2 * K 2%nat 3%nat * q 2%nat * q 3%nat
  + K 3%nat 3%nat * q 3%nat ^ 2%nat.

Lemma step04_sum_square :
  forall (n : nat) (F : Vec),
    sumN n (fun s : nat => sumN n (fun t : nat => F s * F t)) =
    (sumN n F) ^ 2%nat.
Proof.
  intros n F.
  transitivity (sumN n (fun s : nat => F s * sumN n F)).
  { apply sumN_ext. intros s Hs.
    apply sumN_scale_l. }
  rewrite sumN_scale_r.
  ring.
Qed.

Lemma step04_gram_quadratic :
  forall (n m : nat) (L : Mat) (A : Vec),
    sumN n (fun s : nat => sumN n (fun t : nat =>
      (sumN m (fun k : nat => L k s * L k t)) * A s * A t)) =
    sumN m (fun k : nat =>
      (sumN n (fun s : nat => L k s * A s)) ^ 2%nat).
Proof.
  intros n m L A.
  transitivity
    (sumN n (fun s : nat => sumN n (fun t : nat =>
      sumN m (fun k : nat => (L k s * A s) * (L k t * A t))))).
  { apply sumN_ext. intros s Hs.
    apply sumN_ext. intros t Ht.
    transitivity
      ((sumN m (fun k : nat => L k s * L k t)) * (A s * A t)).
    - ring.
    - rewrite <- (sumN_scale_r m (A s * A t)
                    (fun k : nat => L k s * L k t)).
      apply sumN_ext. intros k Hk. ring. }
  transitivity
    (sumN n (fun s : nat => sumN m (fun k : nat =>
      sumN n (fun t : nat => (L k s * A s) * (L k t * A t))))).
  { apply sumN_ext. intros s Hs.
    apply (sumN_comm n m
      (fun t k => (L k s * A s) * (L k t * A t))). }
  transitivity
    (sumN m (fun k : nat => sumN n (fun s : nat =>
      sumN n (fun t : nat => (L k s * A s) * (L k t * A t))))).
  { apply (sumN_comm n m
      (fun s k => sumN n (fun t : nat =>
        (L k s * A s) * (L k t * A t)))). }
  apply sumN_ext. intros k Hk.
  apply (step04_sum_square n (fun i : nat => L k i * A i)).
Qed.

Lemma step04_bilin4_symmetric_expansion :
  forall (K : Mat) (q : Vec),
    (forall i j : nat, K i j = K j i) ->
    step04_bilin4 K q = step04_bilin4_explicit K q.
Proof.
  intros K q Hsym.
  unfold step04_bilin4, step04_bilin4_explicit.
  unfold sumN. simpl.
  rewrite (Hsym 1%nat 0%nat), (Hsym 2%nat 0%nat), (Hsym 3%nat 0%nat),
          (Hsym 2%nat 1%nat), (Hsym 3%nat 1%nat), (Hsym 3%nat 2%nat).
  ring.
Qed.

Theorem step04_local_blocks :
  forall (P : Param4) (Nst Nfeat jsec : nat)
         (L_state Kcov L_mat : Mat) (A : Vec),
    (forall a b : nat, Kcov a b = Kcov b a) ->
    (exp (- (1 / 2) *
          sumN Nst (fun s : nat => sumN Nst (fun t : nat =>
            (sumN Nfeat (fun k : nat => L_state k s * L_state k t)) * A s * A t)))
     = exp (- (1 / 2) *
          sumN Nfeat (fun k : nat =>
            (sumN Nst (fun s : nat => L_state k s * A s)) ^ 2%nat)))
    /\
    (- (1 / 2) *
        sumN Nfeat (fun k : nat =>
          (sumN 4%nat (fun i : nat =>
            L_mat i k * step04_param_current P jsec i)) ^ 2%nat)
      = - (1 / 2) *
        quad_form 4%nat (mat_mul_gram 4%nat Nfeat L_mat)
          (step04_param_current P jsec))
    /\
    (- (1 / 2) * step04_bilin4 Kcov (step04_param_current P jsec)
      = - (1 / 2) * step04_bilin4_explicit Kcov (step04_param_current P jsec)).
Proof.
  intros P Nst Nfeat jsec L_state Kcov L_mat A Hsym.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - f_equal.
    rewrite step04_gram_quadratic.
    reflexivity.
  - apply eq08_gaussian_factor_quadratic_identity.
  - rewrite (step04_bilin4_symmetric_expansion
               Kcov (step04_param_current P jsec) Hsym).
    reflexivity.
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

Theorem v0236_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (P : Param4) (Nst Nfeat jsec : nat)
         (L_state Kcov L_mat : Mat) (A : Vec),
    (forall a b : nat, Kcov a b = Kcov b a) ->
    (exp (- (1 / 2) *
          sumN Nst (fun s : nat => sumN Nst (fun t : nat =>
            (sumN Nfeat (fun k : nat => L_state k s * L_state k t)) * A s * A t)))
     = exp (- (1 / 2) *
          sumN Nfeat (fun k : nat =>
            (sumN Nst (fun s : nat => L_state k s * A s)) ^ 2%nat)))
    /\
    (- (1 / 2) *
        sumN Nfeat (fun k : nat =>
          (sumN 4%nat (fun i : nat =>
            L_mat i k * step04_param_current P jsec i)) ^ 2%nat)
      = - (1 / 2) *
        quad_form 4%nat (mat_mul_gram 4%nat Nfeat L_mat)
          (step04_param_current P jsec))
    /\
    (- (1 / 2) * step04_bilin4 Kcov (step04_param_current P jsec)
      = - (1 / 2) * step04_bilin4_explicit Kcov (step04_param_current P jsec))).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
