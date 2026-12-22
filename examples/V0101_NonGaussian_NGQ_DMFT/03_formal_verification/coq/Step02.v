From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0101_ngq_step02_dirac_and_kesten_step :
  forall (N : nat) (phicur phinext : Vec) (p : Param3)
         (Delta r gamma_w inv_sqrtN m_mu m_pi tau
          i_t gamma_k rho F c_i c_j u_i u_j v_i v_j tau_k : R),
    Delta = r + gamma_w * dot N (p_w p) phinext * inv_sqrtN
                - dot N (p_w p) phicur * inv_sqrtN ->
    tau = m_mu - m_pi ->
    let d := @dirac_eval in
    (Delta - r - gamma_w * dot N (p_w p) phinext * inv_sqrtN
           + dot N (p_w p) phicur * inv_sqrtN = 0) /\
    (tau - m_mu + m_pi = 0) /\
    ((i_t + gamma_k * rho * F) ^ 2 =
       i_t ^ 2 + 2 * gamma_k * i_t * rho * F
         + gamma_k ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros N phicur phinext p Delta r gamma_w inv_sqrtN m_mu m_pi tau
         i_t gamma_k rho F c_i c_j u_i u_j v_i v_j tau_k HDelta Htau.
  cbv zeta.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - rewrite HDelta. ring.
  - rewrite Htau. ring.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma_k rho F c_i c_j u_i u_j v_i v_j tau_k) as H39.
    cbv zeta in H39.
    destruct H39 as [HF _].
    exact HF.
Qed.
