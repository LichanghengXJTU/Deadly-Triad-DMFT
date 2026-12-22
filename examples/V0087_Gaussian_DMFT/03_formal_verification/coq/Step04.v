From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_SGA (Q D : nat) (K : Mat) (J : nat -> Vec) : R :=
  - (1 / 2) * sumN Q (fun i => sumN Q (fun j => K i j * dot D (J i) (J j))).

Definition step04_SGA_expanded (Q D : nat) (J : nat -> Vec)
    (x : nat -> R) (delta : Mat) : R :=
  - (1 / 2) *
    (sumN Q (fun i => sumN Q (fun j => dot D (J i) (J j))) +
     sumN Q (fun i => sumN Q (fun j => x i * x j * dot D (J i) (J j))) +
     sumN Q (fun i => sumN Q (fun j => delta i j * dot D (J i) (J j)))).

Theorem v0087_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q_vec : Vec)
         (Q Dv : nat) (Kernel : Mat) (Jv : nat -> Vec)
         (x : nat -> R) (delta : Mat),
    (forall i j, (i < Q)%nat -> (j < Q)%nat ->
      Kernel i j = 1 + x i * x j + delta i j) ->
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q_vec i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q_vec )
    /\
    ( step04_SGA Q Dv Kernel Jv = step04_SGA_expanded Q Dv Jv x delta ).
Proof.
  intros D K_dim L_mat q_vec Q Dv Kernel Jv x delta HK.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold step04_SGA, step04_SGA_expanded.
    assert (Hpoint : forall i j, (i < Q)%nat -> (j < Q)%nat ->
      Kernel i j * dot Dv (Jv i) (Jv j) =
      dot Dv (Jv i) (Jv j) +
      x i * x j * dot Dv (Jv i) (Jv j) +
      delta i j * dot Dv (Jv i) (Jv j)).
    { intros i j Hi Hj.
      rewrite (HK i j Hi Hj).
      ring. }
    assert (Hrow : forall i, (i < Q)%nat ->
      sumN Q (fun j => Kernel i j * dot Dv (Jv i) (Jv j)) =
      sumN Q (fun j => dot Dv (Jv i) (Jv j)) +
      sumN Q (fun j => x i * x j * dot Dv (Jv i) (Jv j)) +
      sumN Q (fun j => delta i j * dot Dv (Jv i) (Jv j))).
    { intros i Hi.
      rewrite (sumN_ext Q
        (fun j => Kernel i j * dot Dv (Jv i) (Jv j))
        (fun j => dot Dv (Jv i) (Jv j) +
                  x i * x j * dot Dv (Jv i) (Jv j) +
                  delta i j * dot Dv (Jv i) (Jv j))
        (fun j Hj => Hpoint i j Hi Hj)).
      rewrite sumN_plus.
      rewrite sumN_plus.
      reflexivity. }
    rewrite (sumN_ext Q
      (fun i => sumN Q (fun j => Kernel i j * dot Dv (Jv i) (Jv j)))
      (fun i => sumN Q (fun j => dot Dv (Jv i) (Jv j)) +
                sumN Q (fun j => x i * x j * dot Dv (Jv i) (Jv j)) +
                sumN Q (fun j => delta i j * dot Dv (Jv i) (Jv j)))
      (fun i Hi => Hrow i Hi)).
    rewrite sumN_plus.
    rewrite sumN_plus.
    reflexivity.
Qed.
