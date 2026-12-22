From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_sum3 (p : Param3) : Vec :=
  fun i => p_w p i + p_pi p i + p_mu p i.

Definition step04_B (N : nat) (K : Mat) (u v : Vec) : R :=
  sumN N (fun i => sumN N (fun j => K i j * u i * v j)).

Lemma step04_B_sym :
  forall (N : nat) (K : Mat) (u v : Vec),
    (forall i j, (i < N)%nat -> (j < N)%nat -> K i j = K j i) ->
    step04_B N K u v = step04_B N K v u.
Proof.
  intros N K u v HK.
  unfold step04_B.
  rewrite (sumN_comm N N (fun i j => K i j * u i * v j)).
  apply sumN_ext; intros i Hi.
  apply sumN_ext; intros j Hj.
  specialize (HK j i Hj Hi).
  rewrite HK.
  ring.
Qed.

Lemma step04_B_sum3_expand :
  forall (N : nat) (K : Mat) (p : Param3),
    step04_B N K (step04_sum3 p) (step04_sum3 p) =
      step04_B N K (p_w p) (p_w p)
    + step04_B N K (p_pi p) (p_pi p)
    + step04_B N K (p_mu p) (p_mu p)
    + step04_B N K (p_w p) (p_pi p)
    + step04_B N K (p_pi p) (p_w p)
    + step04_B N K (p_w p) (p_mu p)
    + step04_B N K (p_mu p) (p_w p)
    + step04_B N K (p_pi p) (p_mu p)
    + step04_B N K (p_mu p) (p_pi p).
Proof.
  intros N K p.
  unfold step04_B, step04_sum3.
  transitivity
    (sumN N (fun i => sumN N (fun j =>
      K i j * p_w p i * p_w p j
    + K i j * p_pi p i * p_pi p j
    + K i j * p_mu p i * p_mu p j
    + K i j * p_w p i * p_pi p j
    + K i j * p_pi p i * p_w p j
    + K i j * p_w p i * p_mu p j
    + K i j * p_mu p i * p_w p j
    + K i j * p_pi p i * p_mu p j
    + K i j * p_mu p i * p_pi p j))).
  - apply sumN_ext; intros i Hi.
    apply sumN_ext; intros j Hj.
    ring.
  - symmetry.
    repeat rewrite <- sumN_plus.
    apply sumN_ext; intros i Hi.
    repeat rewrite <- sumN_plus.
    reflexivity.
Qed.

Theorem v0047_step04_gaussian_bilinear_expansion :
  forall (N D Kdim : nat) (K : Mat) (p : Param3) (L : Mat) (qvec : Vec),
    (forall i j, (i < N)%nat -> (j < N)%nat -> K i j = K j i) ->
    ( - (1 / 2) * sumN Kdim (fun k => (sumN D (fun i => L i k * qvec i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D Kdim L) qvec )
    /\
    ( step04_B N K (step04_sum3 p) (step04_sum3 p)
      = step04_B N K (p_w p) (p_w p)
      + step04_B N K (p_pi p) (p_pi p)
      + step04_B N K (p_mu p) (p_mu p)
      + 2 * ( step04_B N K (p_w p) (p_pi p)
            + step04_B N K (p_w p) (p_mu p)
            + step04_B N K (p_pi p) (p_mu p) ) ).
Proof.
  intros N D Kdim K p L qvec HK.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D Kdim L qvec).
  - rewrite (step04_B_sum3_expand N K p).
    assert (H1 : step04_B N K (p_pi p) (p_w p) =
                 step04_B N K (p_w p) (p_pi p))
      by (apply step04_B_sym; exact HK).
    assert (H2 : step04_B N K (p_mu p) (p_w p) =
                 step04_B N K (p_w p) (p_mu p))
      by (apply step04_B_sym; exact HK).
    assert (H3 : step04_B N K (p_mu p) (p_pi p) =
                 step04_B N K (p_pi p) (p_mu p))
      by (apply step04_B_sym; exact HK).
    rewrite H1, H2, H3.
    lra.
Qed.
