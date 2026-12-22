From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0021_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (n : nat) (J : Vec) (Kmat : Mat),
    (- (1 / 2) *
       sumN K_dim
         (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       dot n J (fun i => sumN n (fun j => Kmat i j * J j)) =
     - (1 / 2) *
       sumN n (fun j => sumN n (fun i => J i * Kmat i j * J j))).
Proof.
  intros D K_dim L_mat q n J Kmat.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hbil :
        dot n J (fun i => sumN n (fun j => Kmat i j * J j)) =
        sumN n (fun j => sumN n (fun i => J i * Kmat i j * J j))).
    { unfold dot.
      transitivity
        (sumN n (fun i => sumN n (fun j => J i * Kmat i j * J j))).
      - apply sumN_ext; intros i Hi.
        rewrite <- sumN_scale_l.
        apply sumN_ext; intros j Hj.
        ring.
      - rewrite sumN_comm.
        reflexivity. }
    rewrite Hbil.
    reflexivity.
Qed.
