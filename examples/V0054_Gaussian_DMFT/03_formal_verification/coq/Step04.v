From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_quad_bilin (n : nat) (K : Mat) (J : Vec) : R :=
  sumN n (fun i => J i * dot n (fun j => K i j) J).

Lemma Step04_sumN3 : forall f : nat -> R, sumN 3%nat f = f 0%nat + f 1%nat + f 2%nat.
Proof.
  intro f.
  cbn [sumN].
  ring.
Qed.

Theorem v0054_step04_gaussian_bilinear_expansion :
  forall (N Kdim : nat) (L : Mat) (q J : Vec) (K : Mat),
    K 0%nat 1%nat = K 1%nat 0%nat ->
    K 0%nat 2%nat = K 2%nat 0%nat ->
    K 1%nat 2%nat = K 2%nat 1%nat ->
    (
      - (1 / 2) * sumN Kdim (fun k => (sumN N (fun i => L i k * q i)) ^ 2)
      = - (1 / 2) * quad_form N (mat_mul_gram N Kdim L) q
    ) /\
    (
      Step04_quad_bilin 3%nat K J =
      K 0%nat 0%nat * J 0%nat * J 0%nat + K 1%nat 1%nat * J 1%nat * J 1%nat + K 2%nat 2%nat * J 2%nat * J 2%nat
      + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat
    ).
Proof.
  intros N Kdim L q J K H01 H02 H12.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold Step04_quad_bilin, dot.
    repeat rewrite Step04_sumN3.
    rewrite <- H01, <- H02, <- H12.
    ring.
Qed.
