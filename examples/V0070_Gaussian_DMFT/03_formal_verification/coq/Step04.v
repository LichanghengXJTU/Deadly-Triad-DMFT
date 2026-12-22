From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_symmetric_bilinear (K : Mat) (J : Vec) : R :=
  K 0%nat 0%nat * J 0%nat * J 0%nat
  + K 1%nat 1%nat * J 1%nat * J 1%nat
  + K 2%nat 2%nat * J 2%nat * J 2%nat
  + K 3%nat 3%nat * J 3%nat * J 3%nat
  + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat
  + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
  + 2 * K 0%nat 3%nat * J 0%nat * J 3%nat
  + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat
  + 2 * K 1%nat 3%nat * J 1%nat * J 3%nat
  + 2 * K 2%nat 3%nat * J 2%nat * J 3%nat.

Theorem v0070_step04_gaussian_bilinear_expansion :
  forall (K : Mat) (J : Vec)
         (D K_dim : nat) (L_mat : Mat) (q : Vec),
    (forall i j : nat, K i j = K j i) ->
    (dot 4%nat J (fun i => sumN 4%nat (fun j => K i j * J j))
       = step04_symmetric_bilinear K J
     /\ - (1 / 2) * dot 4%nat J (fun i => sumN 4%nat (fun j => K i j * J j))
       = - (1 / 2) * step04_symmetric_bilinear K J
     /\ - (1 / 2) *
          sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) *
          quad_form D (mat_mul_gram D K_dim L_mat) q).
Proof.
  intros K J D K_dim L_mat q Hsym.
  assert (Hbil :
    dot 4%nat J (fun i => sumN 4%nat (fun j => K i j * J j))
      = step04_symmetric_bilinear K J).
  { unfold dot, step04_symmetric_bilinear.
    cbn [sumN].
    assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat).
    { apply Hsym. }
    assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat).
    { apply Hsym. }
    assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat).
    { apply Hsym. }
    assert (H30 : K 3%nat 0%nat = K 0%nat 3%nat).
    { apply Hsym. }
    assert (H31 : K 3%nat 1%nat = K 1%nat 3%nat).
    { apply Hsym. }
    assert (H32 : K 3%nat 2%nat = K 2%nat 3%nat).
    { apply Hsym. }
    rewrite H10, H20, H21, H30, H31, H32.
    ring. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hbil.
  - rewrite Hbil. reflexivity.
  - apply eq08_gaussian_factor_quadratic_identity.
Qed.
