From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0159_step04_gaussian_bilinear_expansion :
  forall (ns nd nk : nat) (lmat : Mat) (qvec : Vec)
         (jvec xvec : Vec) (delta_mat : Mat),
    - (1 / 2) * sumN nk
        (fun k => (sumN nd (fun i => lmat i k * qvec i)) ^ 2)
    = - (1 / 2) * quad_form nd (mat_mul_gram nd nk lmat) qvec
    /\
    - (1 / 2) * sumN ns
        (fun a => jvec a *
           sumN ns (fun b => (1 + xvec a * xvec b + delta_mat a b) * jvec b))
    = - (1 / 2) *
        (sumN ns (fun a => sumN ns (fun b => jvec a * jvec b))
         + sumN ns (fun a => sumN ns (fun b => jvec a * (xvec a * xvec b) * jvec b))
         + sumN ns (fun a => sumN ns (fun b => jvec a * delta_mat a b * jvec b))).
Proof.
  intros ns nd nk lmat qvec jvec xvec delta_mat.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (Hinner :
      forall a : nat,
        jvec a * sumN ns (fun b => (1 + xvec a * xvec b + delta_mat a b) * jvec b)
        = sumN ns (fun b => jvec a * jvec b)
          + sumN ns (fun b => jvec a * (xvec a * xvec b) * jvec b)
          + sumN ns (fun b => jvec a * delta_mat a b * jvec b)).
    {
      intros a.
      rewrite <- (sumN_scale_l ns (jvec a)
                    (fun b => (1 + xvec a * xvec b + delta_mat a b) * jvec b)).
      assert (Hsplit :
        sumN ns (fun b => jvec a * ((1 + xvec a * xvec b + delta_mat a b) * jvec b))
        = sumN ns (fun b =>
             (jvec a * jvec b + jvec a * (xvec a * xvec b) * jvec b)
             + jvec a * delta_mat a b * jvec b)).
      { apply sumN_ext. intros b Hb. ring. }
      rewrite Hsplit.
      rewrite sumN_plus.
      rewrite sumN_plus.
      reflexivity.
    }
    assert (Htot :
      sumN ns (fun a => jvec a *
        sumN ns (fun b => (1 + xvec a * xvec b + delta_mat a b) * jvec b))
      = sumN ns (fun a =>
          sumN ns (fun b => jvec a * jvec b)
          + sumN ns (fun b => jvec a * (xvec a * xvec b) * jvec b)
          + sumN ns (fun b => jvec a * delta_mat a b * jvec b))).
    { apply sumN_ext. intros a Ha. apply Hinner. }
    rewrite Htot.
    rewrite sumN_plus.
    rewrite sumN_plus.
    reflexivity.
Qed.
