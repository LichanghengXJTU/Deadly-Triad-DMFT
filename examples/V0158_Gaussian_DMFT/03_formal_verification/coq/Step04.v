From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0158_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     =
     sumN D (fun i =>
       sumN D (fun j =>
         (sumN K_dim (fun k => L_mat i k * L_mat j k)) * (q i * q j)))).
Proof.
  intros D K_dim L_mat q.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hprod : forall (n : nat) (f g : nat -> R),
        sumN n f * sumN n g =
        sumN n (fun i => sumN n (fun j => f i * g j))).
    { intros n f g.
      rewrite <- (sumN_scale_r n (sumN n g) f).
      apply sumN_ext.
      intros i Hi.
      rewrite <- (sumN_scale_l n (f i) g).
      reflexivity. }
    assert (Hsq : forall k : nat,
        (sumN D (fun i => L_mat i k * q i)) ^ 2 =
        sumN D (fun i =>
          sumN D (fun j =>
            (L_mat i k * q i) * (L_mat j k * q j)))).
    { intros k.
      replace ((sumN D (fun i => L_mat i k * q i)) ^ 2)
        with ((sumN D (fun i => L_mat i k * q i)) *
              (sumN D (fun i => L_mat i k * q i))) by ring.
      exact (Hprod D
        (fun i => L_mat i k * q i)
        (fun j => L_mat j k * q j)). }
    assert (Hsum :
        sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
        =
        sumN K_dim (fun k =>
          sumN D (fun i =>
            sumN D (fun j =>
              (L_mat i k * q i) * (L_mat j k * q j))))).
    { apply sumN_ext.
      intros k Hk.
      exact (Hsq k). }
    rewrite Hsum.
    rewrite (sumN_comm K_dim D
      (fun k i => sumN D (fun j =>
        (L_mat i k * q i) * (L_mat j k * q j)))).
    apply sumN_ext.
    intros i Hi.
    rewrite (sumN_comm K_dim D
      (fun k j => (L_mat i k * q i) * (L_mat j k * q j))).
    apply sumN_ext.
    intros j Hj.
    rewrite <- (sumN_scale_r K_dim (q i * q j)
                  (fun k => L_mat i k * L_mat j k)).
    apply sumN_ext.
    intros k Hk.
    ring.
Qed.
