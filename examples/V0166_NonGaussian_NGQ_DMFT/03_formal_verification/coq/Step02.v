From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0166_ngq_step02_dirac_and_kesten_step :
  forall (G : R -> R -> R) (t1 t2 i_t gamma rho F : R),
    dirac_eval (G t1) (fun h : R -> R => h t2) = G t1 t2 /\
    (let F_next := i_t + gamma * rho * F in
     F_next ^ 2 =
       i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)).
Proof.
  intros G t1 t2 i_t gamma rho F.
  repeat match goal with |- _ /\ _ => split end.
  - simpl.
    reflexivity.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma rho F 0 0 0 0 0 0 0) as H39.
    simpl in H39.
    destruct H39 as [HK _].
    simpl in HK.
    simpl.
    exact HK.
Qed.
