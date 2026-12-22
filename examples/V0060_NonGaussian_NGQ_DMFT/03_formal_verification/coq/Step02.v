From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0060_ngq_step02_dirac_and_kesten_step :
  forall (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R)
         (sigpi m_mu m_pi a_act Delta : R),
    sigpi <> 0 ->
    let Gw := rho * Delta in
    let R_res := a_act - m_pi in
    let Gpi := rho * Delta * R_res / sigpi ^ 2 in
    let kc := F * rho * Delta in
    let ka := F * rho * Delta * R_res / sigpi ^ 2 in
    let F_next := i_t + gamma * rho * F in
    let c_next_i := c_i + u_i + v_i * F in
    let c_next_j := c_j + u_j + v_j * F in
    ((m_mu - m_pi) - m_mu + m_pi = 0)
    /\ (F * Gw = kc)
    /\ (F * Gpi = ka)
    /\ ((F * Gw - kc) * sigpi ^ 2 +
        (sigpi ^ 2 * F * Gpi - sigpi ^ 2 * ka) = 0)
    /\ (F_next ^ 2 =
          i_t ^ 2 + 2 * gamma * i_t * rho * F +
          (gamma ^ 2) * (rho ^ 2) * (F ^ 2))
    /\ (c_next_i * F_next =
          (c_i + u_i) * i_t +
          ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
          (v_i * gamma * rho) * (F ^ 2))
    /\ (c_next_i * c_next_j =
          (c_i + u_i) * (c_j + u_j) +
          ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
          (v_i * v_j) * (F ^ 2))
    /\ (let g_canon := 199 / 200 in
        let sp_canon := 4 / 5 in
        let h_canon := 34 / 25 in
        let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
        1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon)).
Proof.
  intros i_t gamma rho F c_i c_j u_i u_j v_i v_j tau sigpi m_mu m_pi a_act Delta Hsig.
  assert (Hsig2 : sigpi ^ 2 <> 0).
  { intro Hsq.
    assert (Hprod : sigpi * sigpi = 0).
    { replace (sigpi * sigpi) with (sigpi ^ 2) by ring.
      exact Hsq. }
    destruct (Rmult_integral sigpi sigpi Hprod) as [H0 | H0];
      exact (Hsig H0). }
  destruct (eq39_kesten_emphatic_trace_step_and_supercritical_l2
              i_t gamma rho F c_i c_j u_i u_j v_i v_j tau)
    as [HF [Hci [Hcj Hsup]]].
  cbn zeta in Hsup.
  destruct Hsup as [Hsup1 Hsup2].
  cbn zeta.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - ring.
  - ring.
  - field; repeat split; try exact Hsig2; try assumption; try lra; try nra.
  - field; repeat split; try exact Hsig2; try assumption; try lra; try nra.
  - exact HF.
  - exact Hci.
  - exact Hcj.
  - exact Hsup1.
  - exact Hsup2.
Qed.
