From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_SGA_compact (nZ nS : nat)
    (Kz : nat -> nat -> nat -> R) (A : nat -> nat -> R) : R :=
  - (1 / 2) *
    sumN nZ
      (fun z =>
         dot nS
           (fun s => A z s)
           (fun s => sumN nS (fun t => Kz z s t * A z t))).

Definition Step04_SGA_expanded (nZ nS : nat)
    (Kz : nat -> nat -> nat -> R) (A : nat -> nat -> R) : R :=
  - (1 / 2) *
    sumN nZ
      (fun z =>
         sumN nS
           (fun s =>
              sumN nS (fun t => Kz z s t * A z s * A z t))).

Theorem step04_local_blocks :
  forall (D K_dim nZ nS : nat)
         (L_mat : nat -> nat -> R)
         (q : Vec)
         (Kz : nat -> nat -> nat -> R)
         (A : nat -> nat -> R)
         (w_R J : Vec)
         (gvar Jfeat : nat -> R),
    (forall i, (i < D)%nat -> w_R i = 0) ->
    (
      - (1 / 2) *
        sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      =
      - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    )
    /\
    (Step04_SGA_compact nZ nS Kz A =
     Step04_SGA_expanded nZ nS Kz A)
    /\
    (dot D w_R J = 0)
    /\
    (
      exp (sumN D (fun k => - (1 / 2) * (gvar k * (Jfeat k) ^ 2)))
      =
      exp (- (1 / 2) * dot D gvar (fun k => (Jfeat k) ^ 2))
    ).
Proof.
  intros D K_dim nZ nS L_mat q Kz A w_R J gvar Jfeat HwR.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold Step04_SGA_compact, Step04_SGA_expanded, dot.
    assert (Houter :
      sumN nZ
        (fun z =>
           sumN nS
             (fun s =>
                A z s * sumN nS (fun t => Kz z s t * A z t))) =
      sumN nZ
        (fun z =>
           sumN nS
             (fun s =>
                sumN nS (fun t => Kz z s t * A z s * A z t)))).
    { apply sumN_ext. intros z Hz.
      apply sumN_ext. intros s Hs.
      rewrite <- (sumN_scale_l nS (A z s)
                    (fun t => Kz z s t * A z t)).
      apply sumN_ext. intros t Ht. ring. }
    rewrite Houter. reflexivity.
  - unfold dot.
    assert (Hdot :
      sumN D (fun i => w_R i * J i) = sumN D (fun _ => 0)).
    { apply sumN_ext. intros i Hi.
      rewrite (HwR i Hi). ring. }
    rewrite Hdot. apply sumN_zero.
  - unfold dot.
    rewrite <- (sumN_scale_l D (- (1 / 2))
                  (fun k => gvar k * (Jfeat k) ^ 2)).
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

Theorem v0250_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (D K_dim nZ nS : nat)
         (L_mat : nat -> nat -> R)
         (q : Vec)
         (Kz : nat -> nat -> nat -> R)
         (A : nat -> nat -> R)
         (w_R J : Vec)
         (gvar Jfeat : nat -> R),
    (forall i, (i < D)%nat -> w_R i = 0) ->
    (
      - (1 / 2) *
        sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      =
      - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    )
    /\
    (Step04_SGA_compact nZ nS Kz A =
     Step04_SGA_expanded nZ nS Kz A)
    /\
    (dot D w_R J = 0)
    /\
    (
      exp (sumN D (fun k => - (1 / 2) * (gvar k * (Jfeat k) ^ 2)))
      =
      exp (- (1 / 2) * dot D gvar (fun k => (Jfeat k) ^ 2))
    )).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
