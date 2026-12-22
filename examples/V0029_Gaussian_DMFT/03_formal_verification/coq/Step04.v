From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step04_dot_sym : forall (N : nat) (u v : Vec), dot N u v = dot N v u.
Proof.
  intros N u v.
  unfold dot.
  apply sumN_ext.
  intros i Hi.
  ring.
Qed.

Theorem v0029_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N : nat) (J : nat -> Vec) (K : nat -> nat -> R),
    K 1%nat 0%nat = K 0%nat 1%nat ->
    K 2%nat 0%nat = K 0%nat 2%nat ->
    K 2%nat 1%nat = K 1%nat 2%nat ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * sumN 3%nat (fun a => sumN 3%nat (fun b => K a b * dot N (J a) (J b)))
       = - (1 / 2) *
           (K 0%nat 0%nat * dot N (J 0%nat) (J 0%nat)
            + K 1%nat 1%nat * dot N (J 1%nat) (J 1%nat)
            + K 2%nat 2%nat * dot N (J 2%nat) (J 2%nat)
            + 2 * K 0%nat 1%nat * dot N (J 0%nat) (J 1%nat)
            + 2 * K 0%nat 2%nat * dot N (J 0%nat) (J 2%nat)
            + 2 * K 1%nat 2%nat * dot N (J 1%nat) (J 2%nat))).
Proof.
  intros D K_dim L_mat q N J K H10 H20 H21.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hsum :
      sumN 3%nat (fun a => sumN 3%nat (fun b => K a b * dot N (J a) (J b)))
      = K 0%nat 0%nat * dot N (J 0%nat) (J 0%nat)
        + K 1%nat 1%nat * dot N (J 1%nat) (J 1%nat)
        + K 2%nat 2%nat * dot N (J 2%nat) (J 2%nat)
        + 2 * K 0%nat 1%nat * dot N (J 0%nat) (J 1%nat)
        + 2 * K 0%nat 2%nat * dot N (J 0%nat) (J 2%nat)
        + 2 * K 1%nat 2%nat * dot N (J 1%nat) (J 2%nat)).
    { compute [sumN].
      rewrite H10, H20, H21.
      rewrite (step04_dot_sym N (J 1%nat) (J 0%nat)).
      rewrite (step04_dot_sym N (J 2%nat) (J 0%nat)).
      rewrite (step04_dot_sym N (J 2%nat) (J 1%nat)).
      ring. }
    rewrite Hsum.
    reflexivity.
Qed.
