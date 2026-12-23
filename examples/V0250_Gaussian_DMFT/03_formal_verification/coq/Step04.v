From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* Kernel with the Step04 feature decomposition
   K*(i,j) = 1 + x_i x_j + Delta_{i,j}, where Delta records the
   sampling kernel / delta correction. *)
Definition step04_K_from_features (x : Vec) (Delta : Mat) : Mat :=
  fun i j => 1 + x i * x j + Delta i j.

(* Bilinear current sum  sum_i J_i (sum_j K_{ij} J_j). *)
Definition step04_bilinear_form (N : nat) (K : Mat) (J : Vec) : R :=
  sumN N (fun i => J i * sumN N (fun j => K i j * J j)).

(* Expanded feature form:
   (sum_i J_i)(sum_j J_j)
   + (sum_i J_i x_i)(sum_j x_j J_j)
   + sum_i J_i sum_j Delta_{ij} J_j. *)
Definition step04_bilinear_expanded
    (N : nat) (J x : Vec) (Delta : Mat) : R :=
  (dot N J (fun _ : nat => 1)) * (dot N J (fun _ : nat => 1))
  + (dot N J x) * (dot N x J)
  + sumN N (fun i => J i * sumN N (fun j => Delta i j * J j)).

Lemma step04_bilinear_expansion_aux :
  forall (N : nat) (J x : Vec) (Delta : Mat),
    step04_bilinear_form N (step04_K_from_features x Delta) J =
    step04_bilinear_expanded N J x Delta.
Proof.
  intros N J x Delta.
  unfold step04_bilinear_form, step04_bilinear_expanded,
         step04_K_from_features, dot.
  set (SJ := sumN N (fun j : nat => J j * 1)).
  set (SxJ := sumN N (fun j : nat => x j * J j)).
  assert (Hinner : forall i : nat,
    sumN N (fun j : nat => (1 + x i * x j + Delta i j) * J j)
    = sumN N J + x i * SxJ
      + sumN N (fun j : nat => Delta i j * J j)).
  { intros i.
    transitivity
      (sumN N (fun j : nat => J j + x i * (x j * J j) + Delta i j * J j)).
    - apply sumN_ext. intros j Hj. ring.
    - rewrite sumN_plus, sumN_plus, sumN_scale_l.
      subst SxJ. reflexivity. }
  assert (HsumJ : sumN N J = SJ).
  { subst SJ. apply sumN_ext. intros j Hj. ring. }
  transitivity
    (sumN N (fun i : nat =>
       J i * (SJ + x i * SxJ
              + sumN N (fun j : nat => Delta i j * J j)))).
  { apply sumN_ext. intros i Hi.
    rewrite Hinner. rewrite HsumJ. reflexivity. }
  transitivity
    (sumN N (fun i : nat =>
       J i * SJ
       + (J i * x i) * SxJ
       + J i * sumN N (fun j : nat => Delta i j * J j))).
  { apply sumN_ext. intros i Hi. ring. }
  rewrite sumN_plus, sumN_plus.
  rewrite sumN_scale_r.
  rewrite sumN_scale_r.
  rewrite HsumJ.
  reflexivity.
Qed.

Theorem v0250_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N : nat) (J x : Vec) (Delta : Mat),
    ( - (1 / 2) * sumN K_dim
           (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( step04_bilinear_form N (step04_K_from_features x Delta) J
      = step04_bilinear_expanded N J x Delta ).
Proof.
  intros D K_dim L_mat q N J x Delta.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - apply step04_bilinear_expansion_aux.
Qed.
