From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0246_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q J : Vec) (Kmat : Mat),
    sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = quad_form D (mat_mul_gram D K_dim L_mat) q /\
    dot D J (fun i => sumN D (fun j => Kmat i j * J j))
      = sumN D (fun i => sumN D (fun j => J i * (Kmat i j * J j))).
Proof.
  intros D K_dim L_mat q J Kmat.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - pose proof (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q) as H.
    set (S := sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)).
    set (Q := quad_form D (mat_mul_gram D K_dim L_mat) q).
    fold S Q in H.
    change (S = Q).
    assert (H2 : (1 / 2) * S = (1 / 2) * Q) by lra.
    assert (HS : S = 2 * ((1 / 2) * S)) by (field; lra).
    rewrite HS, H2.
    field; lra.
  - unfold dot.
    apply sumN_ext; intros i Hi.
    symmetry.
    exact (sumN_scale_l D (J i) (fun j => Kmat i j * J j)).
Qed.
