From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0084_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
    - (1 / 2) *
      dot K_dim
        (fun k => sumN D (fun i => L_mat i k * q i))
        (fun k => sumN D (fun i => L_mat i k * q i))
    =
    - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q.
Proof.
  intros D K_dim L_mat q.
  assert (Hdot :
    dot K_dim
      (fun k => sumN D (fun i => L_mat i k * q i))
      (fun k => sumN D (fun i => L_mat i k * q i))
    = sumN K_dim
        (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)).
  { unfold dot. apply sumN_ext. intros k Hk. ring. }
  rewrite Hdot.
  apply eq08_gaussian_factor_quadratic_identity.
Qed.
