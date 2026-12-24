From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_zeroVec : Vec := fun _ : nat => 0.

Definition Step04_gauss_quad (D Kdim : nat) (Lmat : Mat) (qvec : Vec) : R :=
  - (1 / 2) * sumN Kdim (fun k : nat =>
      (sumN D (fun i : nat => Lmat i k * qvec i)) ^ 2).

Definition Step04_S_GA_phi (Qphi D : nat) (Kphi : Mat)
    (Jphi : nat -> Vec) : R :=
  - (1 / 2) * sumN Qphi (fun q : nat =>
      sumN Qphi (fun r : nat =>
        Kphi q r * dot D (Jphi q) (Jphi r))).

Definition Step04_S_GA_phi_expanded (Qphi D : nat) (Kphi : Mat)
    (Jphi : nat -> Vec) : R :=
  - (1 / 2) * sumN Qphi (fun q : nat =>
      sumN Qphi (fun r : nat =>
        sumN D (fun k : nat =>
          Kphi q r * (Jphi q k * Jphi r k)))).

Definition Step04_S_GA_psi (Qpsi D : nat) (Kpsi : Mat)
    (Jpsi : nat -> Vec) : R :=
  - (1 / 2) * sumN Qpsi (fun q : nat =>
      sumN Qpsi (fun r : nat =>
        Kpsi q r * dot D (Jpsi q) (Jpsi r))).

Definition Step04_S_GA_psi_expanded (Qpsi D : nat) (Kpsi : Mat)
    (Jpsi : nat -> Vec) : R :=
  - (1 / 2) * sumN Qpsi (fun q : nat =>
      sumN Qpsi (fun r : nat =>
        sumN D (fun k : nat =>
          Kpsi q r * (Jpsi q k * Jpsi r k)))).

Definition Step04_S_GA_action (Qphi Qpsi D : nat)
    (Kphi Kpsi : Mat) (Jphi Jpsi : nat -> Vec) : R :=
  Step04_S_GA_phi Qphi D Kphi Jphi +
  Step04_S_GA_psi Qpsi D Kpsi Jpsi.

Lemma Step04_S_GA_phi_expansion :
  forall (Qphi D : nat) (Kphi : Mat) (Jphi : nat -> Vec),
    Step04_S_GA_phi Qphi D Kphi Jphi =
    Step04_S_GA_phi_expanded Qphi D Kphi Jphi.
Proof.
  intros Qphi D Kphi Jphi.
  unfold Step04_S_GA_phi, Step04_S_GA_phi_expanded, dot.
  f_equal.
  apply sumN_ext.
  intros q Hq.
  apply sumN_ext.
  intros r Hr.
  symmetry.
  apply sumN_scale_l.
Qed.

Lemma Step04_S_GA_psi_expansion :
  forall (Qpsi D : nat) (Kpsi : Mat) (Jpsi : nat -> Vec),
    Step04_S_GA_psi Qpsi D Kpsi Jpsi =
    Step04_S_GA_psi_expanded Qpsi D Kpsi Jpsi.
Proof.
  intros Qpsi D Kpsi Jpsi.
  unfold Step04_S_GA_psi, Step04_S_GA_psi_expanded, dot.
  f_equal.
  apply sumN_ext.
  intros q Hq.
  apply sumN_ext.
  intros r Hr.
  symmetry.
  apply sumN_scale_l.
Qed.

Lemma Step04_dot_zero :
  forall (D : nat) (J : Vec),
    dot D Step04_zeroVec J = 0.
Proof.
  intros D J.
  unfold dot, Step04_zeroVec.
  rewrite (sumN_scale_l D 0 J).
  apply Rmult_0_l.
Qed.

Theorem step04_local_blocks :
  forall (D Qphi Qpsi Kdim : nat)
         (Lmat Kphi Kpsi : Mat) (qvec : Vec)
         (Jphi Jpsi : nat -> Vec) (w_R J : Vec),
    w_R = Step04_zeroVec ->
    (Step04_gauss_quad D Kdim Lmat qvec =
       - (1 / 2) * quad_form D (mat_mul_gram D Kdim Lmat) qvec) /\
    (Step04_S_GA_phi Qphi D Kphi Jphi =
       Step04_S_GA_phi_expanded Qphi D Kphi Jphi) /\
    (Step04_S_GA_psi Qpsi D Kpsi Jpsi =
       Step04_S_GA_psi_expanded Qpsi D Kpsi Jpsi) /\
    (Step04_S_GA_action Qphi Qpsi D Kphi Kpsi Jphi Jpsi =
       Step04_S_GA_phi_expanded Qphi D Kphi Jphi +
       Step04_S_GA_psi_expanded Qpsi D Kpsi Jpsi) /\
    (dot D w_R J = 0).
Proof.
  intros D Qphi Qpsi Kdim Lmat Kphi Kpsi qvec Jphi Jpsi w_R J Hw.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold Step04_gauss_quad.
    exact (eq08_gaussian_factor_quadratic_identity D Kdim Lmat qvec).
  - apply Step04_S_GA_phi_expansion.
  - apply Step04_S_GA_psi_expansion.
  - unfold Step04_S_GA_action.
    rewrite (Step04_S_GA_phi_expansion Qphi D Kphi Jphi).
    rewrite (Step04_S_GA_psi_expansion Qpsi D Kpsi Jpsi).
    reflexivity.
  - rewrite Hw.
    apply Step04_dot_zero.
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

Theorem v0207_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (D Qphi Qpsi Kdim : nat)
         (Lmat Kphi Kpsi : Mat) (qvec : Vec)
         (Jphi Jpsi : nat -> Vec) (w_R J : Vec),
    w_R = Step04_zeroVec ->
    (Step04_gauss_quad D Kdim Lmat qvec =
       - (1 / 2) * quad_form D (mat_mul_gram D Kdim Lmat) qvec) /\
    (Step04_S_GA_phi Qphi D Kphi Jphi =
       Step04_S_GA_phi_expanded Qphi D Kphi Jphi) /\
    (Step04_S_GA_psi Qpsi D Kpsi Jpsi =
       Step04_S_GA_psi_expanded Qpsi D Kpsi Jpsi) /\
    (Step04_S_GA_action Qphi Qpsi D Kphi Kpsi Jphi Jpsi =
       Step04_S_GA_phi_expanded Qphi D Kphi Jphi +
       Step04_S_GA_psi_expanded Qpsi D Kpsi Jpsi) /\
    (dot D w_R J = 0)).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
