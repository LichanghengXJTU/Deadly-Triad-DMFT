From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0065_ngq_step02_dirac_and_kesten_step :
  forall (i_t gamma rho F c_i c_j u_i u_j v_i v_j t1 : R),
    dirac_eval (fun (_ : R) (y : R) => y ^ 2)
      (fun g => g t1 (i_t + gamma * rho * F))
    = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2
    /\
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
      (c_i + u_i) * i_t
      + ((c_i + u_i) * gamma * rho + v_i * i_t) * F
      + (v_i * gamma * rho) * F ^ 2)
    /\
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j)
      + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F
      + (v_i * v_j) * F ^ 2).
Proof.
  intros i_t gamma rho F c_i c_j u_i u_j v_i v_j t1.
  destruct (eq39_kesten_emphatic_trace_step_and_supercritical_l2 i_t gamma rho F c_i c_j u_i u_j v_i v_j 0)
    as [H1 [H2 [H3 _]]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold dirac_eval.
    simpl.
    exact H1.
  - exact H2.
  - exact H3.
Qed.
