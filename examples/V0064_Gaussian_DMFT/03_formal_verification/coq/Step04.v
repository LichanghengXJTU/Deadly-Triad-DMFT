From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0064_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (J : Vec) (KJ : Mat),
    (forall i j : nat, KJ i j = KJ j i) ->
    (- (1 / 2) * sumN K_dim
         (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (sumN 4 (fun i => sumN 4 (fun j => J i * KJ i j * J j))
       = J 0%nat * (KJ 0%nat 0%nat * J 0%nat
                  + KJ 0%nat 1%nat * J 1%nat
                  + KJ 0%nat 2%nat * J 2%nat
                  + KJ 0%nat 3%nat * J 3%nat)
       + J 1%nat * (KJ 0%nat 1%nat * J 0%nat
                  + KJ 1%nat 1%nat * J 1%nat
                  + KJ 1%nat 2%nat * J 2%nat
                  + KJ 1%nat 3%nat * J 3%nat)
       + J 2%nat * (KJ 0%nat 2%nat * J 0%nat
                  + KJ 1%nat 2%nat * J 1%nat
                  + KJ 2%nat 2%nat * J 2%nat
                  + KJ 2%nat 3%nat * J 3%nat)
       + J 3%nat * (KJ 0%nat 3%nat * J 0%nat
                  + KJ 1%nat 3%nat * J 1%nat
                  + KJ 2%nat 3%nat * J 2%nat
                  + KJ 3%nat 3%nat * J 3%nat)).
Proof.
  intros D K_dim L_mat q J KJ Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - cbn [sumN].
    rewrite (Hsym 1%nat 0%nat).
    rewrite (Hsym 2%nat 0%nat).
    rewrite (Hsym 2%nat 1%nat).
    rewrite (Hsym 3%nat 0%nat).
    rewrite (Hsym 3%nat 1%nat).
    rewrite (Hsym 3%nat 2%nat).
    ring.
Qed.
