From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0069_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (N : nat) (u v : Vec),
    (- (1 / 2) *
        sumN K_dim (fun k : nat =>
          (sumN D (fun i : nat => L_mat i k * q i)) ^ 2) =
      - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (dot N (fun i : nat => u i + v i) (fun i : nat => u i + v i) =
      dot N u u + 2 * dot N u v + dot N v v).
Proof.
  intros D K_dim L_mat q N u v.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot.
    assert (Hsq :
      sumN N (fun i : nat => (u i + v i) * (u i + v i)) =
      sumN N (fun i : nat => u i * u i + 2 * (u i * v i) + v i * v i)).
    { apply sumN_ext.
      intros i Hi.
      ring. }
    rewrite Hsq.
    rewrite sumN_plus.
    rewrite sumN_plus.
    rewrite sumN_scale_l.
    ring.
Qed.
