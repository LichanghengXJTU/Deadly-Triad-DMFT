From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_mv (n : nat) (A : Mat) (v : Vec) : Vec :=
  fun i => sumN n (fun j => A i j * v j).

Theorem step04_local_blocks :
  forall (D N M : nat) (L_phi L_psi : Mat) (q A_phi A_psi : Vec)
         (KB : KernelBlocks),
    (- (1 / 2) * sumN N (fun k => (sumN D (fun i => L_phi i k * q i)) ^ 2)
     + - (1 / 2) * sumN M (fun k => (sumN D (fun i => L_psi i k * q i)) ^ 2)
     =
     - (1 / 2) * quad_form D (mat_mul_gram D N L_phi) q
     + - (1 / 2) * quad_form D (mat_mul_gram D M L_psi) q)
    /\
    (- (1 / 2) *
       (dot N A_phi (step04_mv N (mat_pp KB) A_phi)
        + dot M A_psi (step04_mv M (mat_ss KB) A_psi))
     =
     - (1 / 2) *
       (sumN N (fun i => sumN N (fun j => A_phi i * (mat_pp KB i j * A_phi j)))
        + sumN M (fun i => sumN M (fun j => A_psi i * (mat_ss KB i j * A_psi j))))).
Proof.
  intros D N M L_phi L_psi q A_phi A_psi KB.
  repeat match goal with |- _ /\ _ => split end.
  - rewrite (eq08_gaussian_factor_quadratic_identity D N L_phi q).
    rewrite (eq08_gaussian_factor_quadratic_identity D M L_psi q).
    reflexivity.
  - unfold dot, step04_mv.
    assert (Hphi :
      sumN N (fun i => A_phi i * sumN N (fun j => mat_pp KB i j * A_phi j))
      =
      sumN N (fun i => sumN N (fun j => A_phi i * (mat_pp KB i j * A_phi j)))).
    { apply sumN_ext; intros i Hi.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros j Hj.
      ring. }
    assert (Hpsi :
      sumN M (fun i => A_psi i * sumN M (fun j => mat_ss KB i j * A_psi j))
      =
      sumN M (fun i => sumN M (fun j => A_psi i * (mat_ss KB i j * A_psi j)))).
    { apply sumN_ext; intros i Hi.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros j Hj.
      ring. }
    rewrite Hphi, Hpsi.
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

Theorem v0208_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (D N M : nat) (L_phi L_psi : Mat) (q A_phi A_psi : Vec)
         (KB : KernelBlocks),
    (- (1 / 2) * sumN N (fun k => (sumN D (fun i => L_phi i k * q i)) ^ 2)
     + - (1 / 2) * sumN M (fun k => (sumN D (fun i => L_psi i k * q i)) ^ 2)
     =
     - (1 / 2) * quad_form D (mat_mul_gram D N L_phi) q
     + - (1 / 2) * quad_form D (mat_mul_gram D M L_psi) q)
    /\
    (- (1 / 2) *
       (dot N A_phi (step04_mv N (mat_pp KB) A_phi)
        + dot M A_psi (step04_mv M (mat_ss KB) A_psi))
     =
     - (1 / 2) *
       (sumN N (fun i => sumN N (fun j => A_phi i * (mat_pp KB i j * A_phi j)))
        + sumN M (fun i => sumN M (fun j => A_psi i * (mat_ss KB i j * A_psi j)))))).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
