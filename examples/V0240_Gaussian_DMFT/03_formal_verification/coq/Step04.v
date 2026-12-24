From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_feature_lin (D K_dim : nat) (L_mat : Mat) (q : Vec) (k : nat) : R :=
  sumN D (fun s => L_mat s k * q s).

Definition step04_gram_entry (K_dim : nat) (L_mat : Mat) (s t : nat) : R :=
  sumN K_dim (fun k => L_mat s k * L_mat t k).

Definition step04_SGA_factor (D K_dim : nat) (L_mat : Mat) (q : Vec) : R :=
  - (1 / 2) * sumN K_dim (fun k => (step04_feature_lin D K_dim L_mat q k) ^ 2).

Definition step04_SGA_bilinear (D K_dim : nat) (L_mat : Mat) (q : Vec) : R :=
  - (1 / 2) *
    sumN D (fun s =>
      sumN D (fun t => step04_gram_entry K_dim L_mat s t * q s * q t)).

Lemma step04_sumN_product :
  forall (n : nat) (f g : nat -> R),
    sumN n f * sumN n g =
    sumN n (fun i => sumN n (fun j => f i * g j)).
Proof.
  intros n f g.
  symmetry.
  transitivity (sumN n (fun i => f i * sumN n g)).
  - apply sumN_ext.
    intros i Hi.
    apply sumN_scale_l.
  - apply sumN_scale_r.
Qed.

Lemma step04_SGA_bilinear_eq_factor :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
    step04_SGA_bilinear D K_dim L_mat q =
    step04_SGA_factor D K_dim L_mat q.
Proof.
  intros D K_dim L_mat q.
  unfold step04_SGA_bilinear, step04_SGA_factor, step04_gram_entry, step04_feature_lin.
  assert (Hsum :
    sumN D (fun s =>
      sumN D (fun t =>
        (sumN K_dim (fun k => L_mat s k * L_mat t k)) * q s * q t)) =
    sumN K_dim (fun k =>
      (sumN D (fun s => L_mat s k * q s)) ^ 2)).
  {
    transitivity (sumN D (fun s =>
      sumN D (fun t =>
        sumN K_dim (fun k =>
          (L_mat s k * q s) * (L_mat t k * q t))))).
    - apply sumN_ext; intros s Hs.
      apply sumN_ext; intros t Ht.
      replace ((sumN K_dim (fun k => L_mat s k * L_mat t k)) * q s * q t)
        with ((sumN K_dim (fun k => L_mat s k * L_mat t k)) * (q s * q t))
        by ring.
      rewrite <- sumN_scale_r.
      apply sumN_ext; intros k Hk.
      ring.
    - transitivity (sumN D (fun s =>
        sumN K_dim (fun k =>
          sumN D (fun t =>
            (L_mat s k * q s) * (L_mat t k * q t))))).
      + apply sumN_ext; intros s Hs.
        apply sumN_comm.
      + transitivity (sumN K_dim (fun k =>
          sumN D (fun s =>
            sumN D (fun t =>
              (L_mat s k * q s) * (L_mat t k * q t))))).
        * apply sumN_comm.
        * apply sumN_ext; intros k Hk.
          transitivity
            ((sumN D (fun s => L_mat s k * q s)) *
             (sumN D (fun s => L_mat s k * q s))).
          -- symmetry.
             apply step04_sumN_product.
          -- ring.
  }
  rewrite Hsum.
  reflexivity.
Qed.

Theorem step04_local_blocks :
  forall (D K_dim : nat) (L_mat : Mat) (q w_R : Vec),
    (forall i, (i < D)%nat -> w_R i = 0) ->
    (step04_SGA_factor D K_dim L_mat q =
       - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\ (step04_SGA_bilinear D K_dim L_mat q =
          step04_SGA_factor D K_dim L_mat q)
    /\ (step04_SGA_bilinear D K_dim L_mat q + dot D w_R q =
          step04_SGA_bilinear D K_dim L_mat q).
Proof.
  intros D K_dim L_mat q w_R HwR.
  repeat match goal with |- _ /\ _ => split end.
  - unfold step04_SGA_factor, step04_feature_lin.
    apply eq08_gaussian_factor_quadratic_identity.
  - apply step04_SGA_bilinear_eq_factor.
  - assert (Hzero : dot D w_R q = 0).
    {
      unfold dot.
      transitivity (sumN D (fun _ => 0)).
      - apply sumN_ext; intros i Hi.
        rewrite (HwR i Hi).
        ring.
      - apply sumN_zero.
    }
    rewrite Hzero.
    ring.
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

Theorem v0240_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q w_R : Vec),
    (forall i, (i < D)%nat -> w_R i = 0) ->
    (step04_SGA_factor D K_dim L_mat q =
       - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\ (step04_SGA_bilinear D K_dim L_mat q =
          step04_SGA_factor D K_dim L_mat q)
    /\ (step04_SGA_bilinear D K_dim L_mat q + dot D w_R q =
          step04_SGA_bilinear D K_dim L_mat q)).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
