From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0186_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N : nat) (K : Mat) (J : nat -> Vec),
    (forall i j : nat, K i j = K j i) ->
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       sumN 3%nat (fun i => sumN 3%nat (fun j => K i j * dot N (J i) (J j))) =
     - (1 / 2) * K 0%nat 0%nat * dot N (J 0%nat) (J 0%nat)
     - (1 / 2) * K 1%nat 1%nat * dot N (J 1%nat) (J 1%nat)
     - (1 / 2) * K 2%nat 2%nat * dot N (J 2%nat) (J 2%nat)
     - K 0%nat 1%nat * dot N (J 0%nat) (J 1%nat)
     - K 0%nat 2%nat * dot N (J 0%nat) (J 2%nat)
     - K 1%nat 2%nat * dot N (J 1%nat) (J 2%nat)).
Proof.
  intros D K_dim L_mat q N K J HK.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hdot : forall u v : Vec, dot N u v = dot N v u).
    { intros u v. unfold dot. apply sumN_ext. intros i Hi. ring. }
    cbn [sumN].
    replace (K 1%nat 0%nat) with (K 0%nat 1%nat) by (apply HK).
    replace (K 2%nat 0%nat) with (K 0%nat 2%nat) by (apply HK).
    replace (K 2%nat 1%nat) with (K 1%nat 2%nat) by (apply HK).
    rewrite (Hdot (J 1%nat) (J 0%nat)).
    rewrite (Hdot (J 2%nat) (J 0%nat)).
    rewrite (Hdot (J 2%nat) (J 1%nat)).
    field; repeat split; try lra; try nra.
Qed.
