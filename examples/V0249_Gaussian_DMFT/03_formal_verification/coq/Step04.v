From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_sector_vec (p : Param4) (s : nat) : Vec :=
  fun k : nat =>
    match k with
    | O => p4_w p s
    | S O => p4_pi p s
    | S (S O) => p4_mu p s
    | S (S (S O)) => p4_aux p s
    | _ => 0
    end.

Definition Step04_inner4 (p q : Param4) (s s' : nat) : R :=
  p4_w p s * p4_w q s' +
  p4_pi p s * p4_pi q s' +
  p4_mu p s * p4_mu q s' +
  p4_aux p s * p4_aux q s'.

Lemma Step04_dot4_inner :
  forall (p q : Param4) (s s' : nat),
    dot 4 (Step04_sector_vec p s) (Step04_sector_vec q s') =
    Step04_inner4 p q s s'.
Proof.
  intros p q s s'.
  unfold dot, Step04_sector_vec, Step04_inner4.
  simpl.
  ring.
Qed.

Definition Step04_Q_compact (S : nat) (Kstar : Mat) (J : Param4) : R :=
  sumN S (fun s =>
    sumN S (fun s' =>
      Kstar s s' * dot 4 (Step04_sector_vec J s) (Step04_sector_vec J s'))).

Definition Step04_Q_expanded (S : nat) (Kstar : Mat) (J : Param4) : R :=
  sumN S (fun s =>
    sumN S (fun s' =>
      Kstar s s' * Step04_inner4 J J s s')).

Lemma Step04_Q_compact_eq_expanded :
  forall (S : nat) (Kstar : Mat) (J : Param4),
    Step04_Q_compact S Kstar J = Step04_Q_expanded S Kstar J.
Proof.
  intros S Kstar J.
  unfold Step04_Q_compact, Step04_Q_expanded.
  apply sumN_ext; intros s Hs.
  apply sumN_ext; intros s' Hs'.
  rewrite Step04_dot4_inner.
  reflexivity.
Qed.

Definition Step04_S_GA_compact (S : nat) (Kstar : Mat) (J : Param4) : R :=
  - (1 / 2) * Step04_Q_compact S Kstar J.

Definition Step04_S_GA_expanded (S : nat) (Kstar : Mat) (J : Param4) : R :=
  - (1 / 2) * Step04_Q_expanded S Kstar J.

Definition Step04_gauss_exp_block
    (D K_dim : nat) (L_mat : Mat) (q : Vec) : R :=
  exp (- (1 / 2) *
    sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)).

Definition Step04_gauss_exp_kernel
    (D K_dim : nat) (L_mat : Mat) (q : Vec) : R :=
  exp (- (1 / 2) *
    quad_form D (mat_mul_gram D K_dim L_mat) q).

Theorem v0249_step04_gaussian_bilinear_expansion :
  forall (D K_dim S : nat) (L_mat : Mat) (q : Vec) (Kstar : Mat) (J : Param4),
    Step04_gauss_exp_block D K_dim L_mat q =
      Step04_gauss_exp_kernel D K_dim L_mat q /\
    Step04_S_GA_compact S Kstar J =
      Step04_S_GA_expanded S Kstar J /\
    Step04_S_GA_compact S Kstar J =
      - (1 / 2) * Step04_Q_expanded S Kstar J.
Proof.
  intros D K_dim S L_mat q Kstar J.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold Step04_gauss_exp_block, Step04_gauss_exp_kernel.
    rewrite (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
    reflexivity.
  - unfold Step04_S_GA_compact, Step04_S_GA_expanded.
    rewrite Step04_Q_compact_eq_expanded.
    reflexivity.
  - unfold Step04_S_GA_compact.
    rewrite Step04_Q_compact_eq_expanded.
    reflexivity.
Qed.
