From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0234_ngq_step02_dirac_and_kesten_step :
  forall (m_mu m_pi rho Delta Ract sigpi2 Fcur feta i_t gamma F tau
          c_i c_j u_i u_j v_i v_j : R),
    sigpi2 <> 0 ->
    (dirac_eval (fun x : R => x - m_mu + m_pi)
       (fun phi : R -> R => phi (m_mu - m_pi)) = 0) /\
    ((Fcur * rho * Delta) - Fcur * (rho * Delta)
       + sigpi2 * ((feta * rho * Delta * Ract / sigpi2)
                   - feta * (rho * Delta * Ract / sigpi2)) = 0) /\
    ((i_t + gamma * rho * F) ^ 2 =
       i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros m_mu m_pi rho Delta Ract sigpi2 Fcur feta i_t gamma F tau
         c_i c_j u_i u_j v_i v_j Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold dirac_eval; cbv beta; ring.
  - field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma rho F c_i c_j u_i u_j v_i v_j tau) as H39.
    destruct H39 as [HK _].
    simpl in HK.
    exact HK.
Qed.
