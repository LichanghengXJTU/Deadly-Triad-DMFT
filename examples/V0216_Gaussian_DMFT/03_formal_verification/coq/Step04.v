From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_kstar
  (x : nat -> nat -> R)
  (delta : nat -> nat -> nat -> nat -> R)
  (n b n' b' : nat) : R :=
  1 + x n b * x n' b' + delta n b n' b'.

Definition step04_dot2
  (D : nat)
  (J1 J2 : nat -> nat -> nat -> R)
  (n b n' b' : nat) : R :=
  dot D (fun k => J1 n b k) (fun k => J2 n' b' k).

Definition step04_Q11 (N M D : nat)
  (x : nat -> nat -> R)
  (delta : nat -> nat -> nat -> nat -> R)
  (J : nat -> nat -> nat -> R) : R :=
  sumN N (fun n =>
    sumN M (fun b =>
      sumN N (fun n' =>
        sumN M (fun b' =>
          step04_kstar x delta n b n' b' *
          step04_dot2 D J J n b n' b')))).

Definition step04_Q22 (N M D : nat)
  (x : nat -> nat -> R)
  (delta : nat -> nat -> nat -> nat -> R)
  (J : nat -> nat -> nat -> R) : R :=
  sumN N (fun n =>
    sumN M (fun b =>
      sumN N (fun n' =>
        sumN M (fun b' =>
          step04_kstar x delta n (S b) n' (S b') *
          step04_dot2 D J J n b n' b')))).

Definition step04_Q12 (N M D : nat)
  (x : nat -> nat -> R)
  (delta : nat -> nat -> nat -> nat -> R)
  (J1 J2 : nat -> nat -> nat -> R) : R :=
  sumN N (fun n =>
    sumN M (fun b =>
      sumN N (fun n' =>
        sumN M (fun b' =>
          step04_kstar x delta n b n' (S b') *
          step04_dot2 D J1 J2 n b n' b')))).

Definition step04_Q33 (N M D : nat)
  (x : nat -> nat -> R)
  (delta : nat -> nat -> nat -> nat -> R)
  (J : nat -> nat -> nat -> R) : R :=
  sumN N (fun n =>
    sumN M (fun b =>
      sumN N (fun n' =>
        sumN M (fun b' =>
          step04_kstar x delta n b n' b' *
          step04_dot2 D J J n b n' b')))).

Theorem v0216_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N M : nat) (S_kin : R)
         (x : nat -> nat -> R)
         (delta : nat -> nat -> nat -> nat -> R)
         (Jphi Jphi' Jpsi : nat -> nat -> nat -> R),
    ( - (1 / 2) * sumN K_dim
          (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( S_kin - (1 / 2) *
          (step04_Q11 N M D x delta Jphi +
           step04_Q22 N M D x delta Jphi' +
           step04_Q33 N M D x delta Jpsi +
           2 * step04_Q12 N M D x delta Jphi Jphi') =
      S_kin
      - (1 / 2) * step04_Q11 N M D x delta Jphi
      - (1 / 2) * step04_Q22 N M D x delta Jphi'
      - (1 / 2) * step04_Q33 N M D x delta Jpsi
      - step04_Q12 N M D x delta Jphi Jphi' ).
Proof.
  intros D K_dim L_mat q N M S_kin x delta Jphi Jphi' Jpsi.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - field; try lra.
Qed.
