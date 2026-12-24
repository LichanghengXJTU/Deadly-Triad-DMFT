From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem step04_local_blocks :
  forall (N : nat) (K : nat -> nat -> R) (J : Vec)
         (J0 J1 J2 K00 K01 K02 K11 K12 K22 : R),
    (- (1 / 2) * dot N J (fun s => sumN N (fun t => K s t * J t))
     = - (1 / 2) * sumN N (fun s => sumN N (fun t => K s t * (J s * J t))))
    /\
    (- (1 / 2) *
       sumN 3 (fun i =>
         sumN 3 (fun j =>
           (match i, j with
            | O, O => K00
            | O, S O => K01
            | O, S (S O) => K02
            | S O, O => K01
            | S O, S O => K11
            | S O, S (S O) => K12
            | S (S O), O => K02
            | S (S O), S O => K12
            | _, _ => K22
            end) *
           (match i with O => J0 | S O => J1 | _ => J2 end) *
           (match j with O => J0 | S O => J1 | _ => J2 end)))
     = - (1 / 2) *
         (K00 * J0 * J0 + 2 * K01 * J0 * J1 + 2 * K02 * J0 * J2 +
          K11 * J1 * J1 + 2 * K12 * J1 * J2 + K22 * J2 * J2)).
Proof.
  intros N K J J0 J1 J2 K00 K01 K02 K11 K12 K22.
  split.
  - unfold dot.
    assert (Hdot :
      sumN N (fun s => J s * sumN N (fun t => K s t * J t)) =
      sumN N (fun s => sumN N (fun t => K s t * (J s * J t)))).
    { apply sumN_ext.
      intros s Hs.
      rewrite <- (sumN_scale_l N (J s) (fun t => K s t * J t)).
      apply sumN_ext.
      intros t Ht.
      ring. }
    rewrite Hdot.
    reflexivity.
  - assert (Hexp :
      sumN 3 (fun i =>
        sumN 3 (fun j =>
          (match i, j with
           | O, O => K00
           | O, S O => K01
           | O, S (S O) => K02
           | S O, O => K01
           | S O, S O => K11
           | S O, S (S O) => K12
           | S (S O), O => K02
           | S (S O), S O => K12
           | _, _ => K22
           end) *
          (match i with O => J0 | S O => J1 | _ => J2 end) *
          (match j with O => J0 | S O => J1 | _ => J2 end))) =
      K00 * J0 * J0 + 2 * K01 * J0 * J1 + 2 * K02 * J0 * J2 +
      K11 * J1 * J1 + 2 * K12 * J1 * J2 + K22 * J2 * J2).
    { simpl. ring. }
    rewrite Hexp.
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

Theorem v0205_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (N : nat) (K : nat -> nat -> R) (J : Vec)
         (J0 J1 J2 K00 K01 K02 K11 K12 K22 : R),
    (- (1 / 2) * dot N J (fun s => sumN N (fun t => K s t * J t))
     = - (1 / 2) * sumN N (fun s => sumN N (fun t => K s t * (J s * J t))))
    /\
    (- (1 / 2) *
       sumN 3 (fun i =>
         sumN 3 (fun j =>
           (match i, j with
            | O, O => K00
            | O, S O => K01
            | O, S (S O) => K02
            | S O, O => K01
            | S O, S O => K11
            | S O, S (S O) => K12
            | S (S O), O => K02
            | S (S O), S O => K12
            | _, _ => K22
            end) *
           (match i with O => J0 | S O => J1 | _ => J2 end) *
           (match j with O => J0 | S O => J1 | _ => J2 end)))
     = - (1 / 2) *
         (K00 * J0 * J0 + 2 * K01 * J0 * J1 + 2 * K02 * J0 * J2 +
          K11 * J1 * J1 + 2 * K12 * J1 * J2 + K22 * J2 * J2))).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
