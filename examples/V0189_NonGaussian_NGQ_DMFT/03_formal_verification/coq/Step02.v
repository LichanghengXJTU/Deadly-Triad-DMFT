From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0189_ngq_step02_dirac_and_kesten_step :
  forall (N B : nat) (P : Param3)
         (rho Delta Ract sig2 inext gamma F : R)
         (F_batch phi : nat -> R),
    (sumN B (fun b => (F_batch b * (rho * Delta)) * phi b)
       = (rho * Delta) * sumN B (fun b => F_batch b * phi b))
    /\
    (dot N (fun j => (rho * Delta) * p_w P j) (p_pi P)
       = (rho * Delta) * dot N (p_w P) (p_pi P))
    /\
    ((inext + gamma * rho * F)^2
       = inext^2 + 2 * gamma * inext * rho * F + gamma^2 * rho^2 * F^2).
Proof.
  intros N B P rho Delta Ract sig2 inext gamma F F_batch phi.
  repeat match goal with |- _ /\ _ => split end.
  - transitivity (sumN B (fun b => (rho * Delta) * (F_batch b * phi b))).
    + apply sumN_ext. intros b Hb. ring.
    + apply sumN_scale_l.
  - unfold dot.
    transitivity (sumN N (fun j => (rho * Delta) * (p_w P j * p_pi P j))).
    + apply sumN_ext. intros j Hj. ring.
    + apply sumN_scale_l.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  inext gamma rho F 0 0 0 0 0 0 0) as H39.
    simpl in H39.
    destruct H39 as [HF _].
    exact HF.
Qed.
