From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0175_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q u v : Vec),
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\ (dot D u v = dot D v u)
    /\ (sumN D (fun i => (u i + v i) * (u i + v i))
        = sumN D (fun i => u i * u i) + 2 * dot D u v + sumN D (fun i => v i * v i)).
Proof.
  intros D K_dim L_mat q u v.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot. apply sumN_ext. intros i Hi. ring.
  - unfold dot.
    assert (H1 : sumN D (fun i => (u i + v i) * (u i + v i)) =
                 sumN D (fun i => u i * u i + (2 * (u i * v i) + v i * v i))).
    { apply sumN_ext. intros i Hi. ring. }
    rewrite H1, sumN_plus.
    assert (H2 : sumN D (fun i => 2 * (u i * v i) + v i * v i) =
                 sumN D (fun i => 2 * (u i * v i)) + sumN D (fun i => v i * v i)).
    { apply sumN_plus. }
    rewrite H2, sumN_scale_l.
    ring.
Qed.
