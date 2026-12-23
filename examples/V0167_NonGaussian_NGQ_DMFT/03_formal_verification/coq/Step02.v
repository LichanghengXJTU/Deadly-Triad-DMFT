From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0167_ngq_step02_dirac_and_kesten_step :
  forall (P : Param3)
    (alphac alphapi Fcur rho Delta Ract sigpi : R)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : R),
    sigpi <> 0 ->
    (dirac_eval
       (fun _ : R =>
          dot 1%nat (fun k : nat => p_w P k + p_mu P k)
                (fun k : nat => p_pi P k + p_mu P k))
       (fun f : R -> R => f 0)
       = p_w P 0%nat * p_pi P 0%nat + p_w P 0%nat * p_mu P 0%nat
         + p_mu P 0%nat * p_pi P 0%nat + p_mu P 0%nat * p_mu P 0%nat) /\
    (alphac * Fcur * rho * Delta
       + alphapi * Fcur * rho * Delta * Ract / sigpi ^ 2
       = Fcur * (alphac * (rho * Delta)
                  + alphapi * (rho * Delta * Ract / sigpi ^ 2))) /\
    ((i_t + gamma * rho * F) ^ 2
       = i_t ^ 2 + 2 * gamma * i_t * rho * F
           + gamma ^ 2 * rho ^ 2 * F ^ 2) /\
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F)
       = (c_i + u_i) * i_t
         + ((c_i + u_i) * gamma * rho + v_i * i_t) * F
         + (v_i * gamma * rho) * F ^ 2) /\
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F)
       = (c_i + u_i) * (c_j + u_j)
         + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F
         + (v_i * v_j) * F ^ 2) /\
    (let g_canon := 199 / 200 in
     let sp_canon := 4 / 5 in
     let h_canon := 34 / 25 in
     let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
     1 < base_l2 /\
     1 < base_l2 * exp ((tau ^ 2) / h_canon)).
Proof.
  intros P alphac alphapi Fcur rho Delta Ract sigpi
         i_t gamma F c_i c_j u_i u_j v_i v_j tau Hsig.
  cbv zeta.
  pose proof
    (eq39_kesten_emphatic_trace_step_and_supercritical_l2
       i_t gamma rho F c_i c_j u_i u_j v_i v_j tau) as H39.
  cbv zeta in H39.
  destruct H39 as [H1 [H2 [H3 H4]]].
  repeat match goal with |- _ /\ _ => split end.
  - unfold dirac_eval, dot, sumN; simpl; ring.
  - assert (Hsigsq : sigpi ^ 2 <> 0) by (intro Hzero; apply Hsig; nra).
    field; assumption.
  - exact H1.
  - exact H2.
  - exact H3.
  - exact (proj1 H4).
  - exact (proj2 H4).
Qed.
