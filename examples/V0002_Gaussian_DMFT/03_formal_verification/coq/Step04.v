From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0002_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
    - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
      = - (1 / 2) * sumN K_dim
          (fun k => sumN D (fun i => sumN D (fun j =>
            (L_mat i k * q i) * (L_mat j k * q j)))).
Proof.
  intros D K_dim L_mat q.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - rewrite <- (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
    assert (Hsum :
      sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = sumN K_dim (fun k => sumN D (fun i => sumN D (fun j =>
          (L_mat i k * q i) * (L_mat j k * q j))))).
    { apply sumN_ext; intros k Hk.
      set (s := sumN D (fun i => L_mat i k * q i)).
      change (s ^ 2 = sumN D (fun i => sumN D (fun j =>
        (L_mat i k * q i) * (L_mat j k * q j)))).
      replace (s ^ 2) with (s * sumN D (fun i => L_mat i k * q i))
        by (unfold s; ring).
      rewrite <- (sumN_scale_l D s (fun i => L_mat i k * q i)).
      apply sumN_ext; intros i Hi.
      unfold s.
      rewrite (sumN_scale_l D (L_mat i k * q i)
        (fun j => L_mat j k * q j)).
      ring.
    }
    rewrite Hsum. reflexivity.
Qed.
