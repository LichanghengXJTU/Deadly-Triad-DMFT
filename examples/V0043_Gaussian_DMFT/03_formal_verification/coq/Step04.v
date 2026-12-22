From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0043_step04_gaussian_bilinear_expansion :
  forall (N M : nat) (KB : KernelBlocks) (Jp Js : Vec),
    (dot N Jp (fun i => sumN N (fun j => mat_pp KB i j * Jp j)) =
       sumN N (fun i => sumN N (fun j => Jp i * (mat_pp KB i j * Jp j))))
    /\
    (dot M Js (fun i => sumN M (fun j => mat_ss KB i j * Js j)) =
       sumN M (fun i => sumN M (fun j => Js i * (mat_ss KB i j * Js j))))
    /\
    (exp (- (1 / 2) *
            (dot N Jp (fun i => sumN N (fun j => mat_pp KB i j * Jp j)) +
             dot M Js (fun i => sumN M (fun j => mat_ss KB i j * Js j)))) =
       exp (- (1 / 2) *
            (sumN N (fun i => sumN N (fun j => Jp i * (mat_pp KB i j * Jp j))) +
             sumN M (fun i => sumN M (fun j => Js i * (mat_ss KB i j * Js j))))))
    /\
    (sumN N (fun i => sumN N (fun j => Jp i * (mat_pp KB i j * Jp j))) =
       sumN N (fun j => sumN N (fun i => Jp i * (mat_pp KB i j * Jp j)))).
Proof.
  intros N M KB Jp Js.
  repeat match goal with |- _ /\ _ => split end.
  - unfold dot.
    apply sumN_ext; intros i Hi.
    rewrite <- (sumN_scale_l N (Jp i) (fun j => mat_pp KB i j * Jp j)).
    apply sumN_ext; intros j Hj.
    ring.
  - unfold dot.
    apply sumN_ext; intros i Hi.
    rewrite <- (sumN_scale_l M (Js i) (fun j => mat_ss KB i j * Js j)).
    apply sumN_ext; intros j Hj.
    ring.
  - assert (HAp :
        dot N Jp (fun i => sumN N (fun j => mat_pp KB i j * Jp j)) =
        sumN N (fun i => sumN N (fun j => Jp i * (mat_pp KB i j * Jp j)))).
    { unfold dot.
      apply sumN_ext; intros i Hi.
      rewrite <- (sumN_scale_l N (Jp i) (fun j => mat_pp KB i j * Jp j)).
      apply sumN_ext; intros j Hj.
      ring. }
    assert (HAs :
        dot M Js (fun i => sumN M (fun j => mat_ss KB i j * Js j)) =
        sumN M (fun i => sumN M (fun j => Js i * (mat_ss KB i j * Js j)))).
    { unfold dot.
      apply sumN_ext; intros i Hi.
      rewrite <- (sumN_scale_l M (Js i) (fun j => mat_ss KB i j * Js j)).
      apply sumN_ext; intros j Hj.
      ring. }
    rewrite HAp, HAs.
    reflexivity.
  - apply sumN_comm.
Qed.
