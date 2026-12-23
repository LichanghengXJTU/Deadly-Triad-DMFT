From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_sector_current (p : Param4) : Vec :=
  fun i : nat =>
    match i with
    | O => p4_w p O
    | S O => p4_pi p O
    | S (S O) => p4_mu p O
    | _ => p4_aux p O
    end.

Theorem v0264_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (K4 : Mat) (p : Param4),
    ((- (1 / 2)) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = (- (1 / 2)) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    ((- (1 / 2)) *
       dot 4
         (fun i => sumN 4 (fun j => K4 i j * Step04_sector_current p j))
         (Step04_sector_current p)
      = (- (1 / 2)) *
          sumN 4
            (fun i =>
               sumN 4
                 (fun j =>
                    K4 i j * Step04_sector_current p i *
                    Step04_sector_current p j))).
Proof.
  intros D K_dim L_mat q K4 p.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot.
    apply Rmult_eq_compat_l.
    apply sumN_ext; intros i Hi.
    rewrite <- (sumN_scale_r 4
                  (Step04_sector_current p i)
                  (fun j => K4 i j * Step04_sector_current p j)).
    apply sumN_ext; intros j Hj.
    ring.
Qed.
