From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem step04_local_blocks :
  forall (N M D Nz : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (X Xhat : Param3) (Lmat : Mat) (q A : Vec) (K : Mat),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
       (fun _ : nat => 0) X Xhat =
     S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
       (fun _ : nat => 0) X Xhat)
    /\
    (- (1 / 2) * sumN Nz (fun k => (sumN D (fun i => Lmat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D Nz Lmat) q)
    /\
    (- (1 / 2) * dot Nz A (fun s => sumN Nz (fun t => K s t * A t)) =
     - (1 / 2) * sumN Nz (fun s => sumN Nz (fun t => K s t * A s * A t))).
Proof.
  intros N M D Nz KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         X Xhat Lmat q A K HN HM.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (eq10_post_feature_average_36_term_expansion
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
             (fun _ : nat => 0) X Xhat HN HM).
  - exact (eq08_gaussian_factor_quadratic_identity D Nz Lmat q).
  - unfold dot.
    assert (Hsum :
      sumN Nz (fun s => A s * sumN Nz (fun t => K s t * A t)) =
      sumN Nz (fun s => sumN Nz (fun t => K s t * A s * A t))).
    { apply sumN_ext.
      intros s Hs.
      rewrite <- (sumN_scale_l Nz (A s) (fun t => K s t * A t)).
      apply sumN_ext.
      intros t Ht.
      ring. }
    rewrite Hsum.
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

Theorem v0206_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (N M D Nz : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (X Xhat : Param3) (Lmat : Mat) (q A : Vec) (K : Mat),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
       (fun _ : nat => 0) X Xhat =
     S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
       (fun _ : nat => 0) X Xhat)
    /\
    (- (1 / 2) * sumN Nz (fun k => (sumN D (fun i => Lmat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D Nz Lmat) q)
    /\
    (- (1 / 2) * dot Nz A (fun s => sumN Nz (fun t => K s t * A t)) =
     - (1 / 2) * sumN Nz (fun s => sumN Nz (fun t => K s t * A s * A t)))).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
