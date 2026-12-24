From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_bilin3 (K : Mat) (J : Vec) : R :=
  dot 3%nat J (fun i => sumN 3%nat (fun j => K i j * J j)).

Theorem step04_local_blocks :
  forall (N M S Kp Km : nat)
         (L_phi L_psi A_phi A_psi Ksec : Mat)
         (Jsec : Vec),
    Ksec 1%nat 0%nat = Ksec 0%nat 1%nat ->
    Ksec 2%nat 0%nat = Ksec 0%nat 2%nat ->
    Ksec 2%nat 1%nat = Ksec 1%nat 2%nat ->
    ((- (1 / 2)) *
       sumN N (fun j =>
         sumN Kp (fun k =>
           (sumN S (fun i => L_phi i k * A_phi i j)) ^ 2)) =
     (- (1 / 2)) *
       sumN N (fun j =>
         quad_form S (mat_mul_gram S Kp L_phi)
           (fun i => A_phi i j)))
    /\
    ((- (1 / 2)) *
       sumN M (fun j =>
         sumN Km (fun k =>
           (sumN S (fun i => L_psi i k * A_psi i j)) ^ 2)) =
     (- (1 / 2)) *
       sumN M (fun j =>
         quad_form S (mat_mul_gram S Km L_psi)
           (fun i => A_psi i j)))
    /\
    (step04_bilin3 Ksec Jsec =
       Ksec 0%nat 0%nat * Jsec 0%nat ^ 2
       + 2 * Ksec 0%nat 1%nat * Jsec 0%nat * Jsec 1%nat
       + 2 * Ksec 0%nat 2%nat * Jsec 0%nat * Jsec 2%nat
       + Ksec 1%nat 1%nat * Jsec 1%nat ^ 2
       + 2 * Ksec 1%nat 2%nat * Jsec 1%nat * Jsec 2%nat
       + Ksec 2%nat 2%nat * Jsec 2%nat ^ 2).
Proof.
  intros N M S Kp Km L_phi L_psi A_phi A_psi Ksec Jsec H10 H20 H21.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - rewrite <- (sumN_scale_l N (- (1 / 2))
        (fun j => sumN Kp (fun k =>
          (sumN S (fun i => L_phi i k * A_phi i j)) ^ 2))).
    rewrite <- (sumN_scale_l N (- (1 / 2))
        (fun j => quad_form S (mat_mul_gram S Kp L_phi)
          (fun i => A_phi i j))).
    apply sumN_ext.
    intros j Hj.
    apply eq08_gaussian_factor_quadratic_identity.
  - rewrite <- (sumN_scale_l M (- (1 / 2))
        (fun j => sumN Km (fun k =>
          (sumN S (fun i => L_psi i k * A_psi i j)) ^ 2))).
    rewrite <- (sumN_scale_l M (- (1 / 2))
        (fun j => quad_form S (mat_mul_gram S Km L_psi)
          (fun i => A_psi i j))).
    apply sumN_ext.
    intros j Hj.
    apply eq08_gaussian_factor_quadratic_identity.
  - unfold step04_bilin3, dot.
    simpl.
    rewrite H10, H20, H21.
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

Theorem v0227_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (N M S Kp Km : nat)
         (L_phi L_psi A_phi A_psi Ksec : Mat)
         (Jsec : Vec),
    Ksec 1%nat 0%nat = Ksec 0%nat 1%nat ->
    Ksec 2%nat 0%nat = Ksec 0%nat 2%nat ->
    Ksec 2%nat 1%nat = Ksec 1%nat 2%nat ->
    ((- (1 / 2)) *
       sumN N (fun j =>
         sumN Kp (fun k =>
           (sumN S (fun i => L_phi i k * A_phi i j)) ^ 2)) =
     (- (1 / 2)) *
       sumN N (fun j =>
         quad_form S (mat_mul_gram S Kp L_phi)
           (fun i => A_phi i j)))
    /\
    ((- (1 / 2)) *
       sumN M (fun j =>
         sumN Km (fun k =>
           (sumN S (fun i => L_psi i k * A_psi i j)) ^ 2)) =
     (- (1 / 2)) *
       sumN M (fun j =>
         quad_form S (mat_mul_gram S Km L_psi)
           (fun i => A_psi i j)))
    /\
    (step04_bilin3 Ksec Jsec =
       Ksec 0%nat 0%nat * Jsec 0%nat ^ 2
       + 2 * Ksec 0%nat 1%nat * Jsec 0%nat * Jsec 1%nat
       + 2 * Ksec 0%nat 2%nat * Jsec 0%nat * Jsec 2%nat
       + Ksec 1%nat 1%nat * Jsec 1%nat ^ 2
       + 2 * Ksec 1%nat 2%nat * Jsec 1%nat * Jsec 2%nat
       + Ksec 2%nat 2%nat * Jsec 2%nat ^ 2)).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
