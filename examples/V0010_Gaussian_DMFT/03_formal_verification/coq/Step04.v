From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0010_step04_gaussian_bilinear_expansion :
  forall (D K_dim N : nat) (L_mat : nat -> nat -> R) (q J : Vec) (K : Mat),
    - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) * dot N J (fun b => sumN N (fun c => K b c * J c))
      = - (1 / 2) * sumN N (fun b => sumN N (fun c => J b * J c * K b c)).
Proof.
  intros D K_dim N L_mat q J K.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hinner : forall b : nat,
        J b * sumN N (fun c => K b c * J c)
        = sumN N (fun c => J b * J c * K b c)).
    { intros b.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros c Hc.
      ring.
    }
    assert (Hsum :
      sumN N (fun b => J b * sumN N (fun c => K b c * J c))
      = sumN N (fun b => sumN N (fun c => J b * J c * K b c))).
    { apply sumN_ext.
      intros b Hb.
      exact (Hinner b).
    }
    change (- (1 / 2) *
        sumN N (fun b => J b * sumN N (fun c => K b c * J c))
      = - (1 / 2) *
        sumN N (fun b => sumN N (fun c => J b * J c * K b c))).
    rewrite Hsum.
    reflexivity.
Qed.
