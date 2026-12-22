From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dirac_eval (N : nat) (u v : Vec) : R := dot N u v.

Theorem v0131_ngq_step02_dirac_and_kesten_step :
  forall (M B : nat) (p : Param4) (psi : Vec)
         (feta rho Delta Ftr Ract sigpi2 gamma i_t Fcur
          c_i c_j u_i u_j v_i v_j tau : R)
         (feta_b rho_b Delta_b F_b R_b : nat -> R),
    (0 < M)%nat ->
    sigpi2 <> 0 ->
    feta = 1 + dot M (p4_aux p) psi / sqrt (INR M) ->
    (step02_dirac_eval M (p4_aux p) (fun j => rho * psi j)
       = rho * dot M (p4_aux p) psi) /\
    (feta * (rho * Delta) + Ftr * (rho * Delta * Ract / sigpi2)
       = rho * Delta * (feta + Ftr * Ract / sigpi2)) /\
    (sumN B (fun b =>
        (feta_b b * (rho_b b * Delta_b b))
        + (F_b b * (rho_b b * Delta_b b * R_b b / sigpi2)))
       = sumN B (fun b =>
        rho_b b * Delta_b b * (feta_b b + F_b b * R_b b / sigpi2))) /\
    ((i_t + gamma * rho * Fcur) ^ 2 =
       i_t ^ 2 + 2 * gamma * i_t * rho * Fcur
       + (gamma ^ 2) * (rho ^ 2) * (Fcur ^ 2)).
Proof.
  intros M B p psi feta rho Delta Ftr Ract sigpi2 gamma i_t Fcur
         c_i c_j u_i u_j v_i v_j tau feta_b rho_b Delta_b F_b R_b
         HM Hsig Hf.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold step02_dirac_eval, dot.
    rewrite <- (sumN_scale_l M rho (fun j => p4_aux p j * psi j)).
    apply sumN_ext.
    intros j Hj.
    ring.
  - field; try exact Hsig; try lra; try nra.
  - apply sumN_ext.
    intros b Hb.
    field; try exact Hsig; try lra; try nra.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
        i_t gamma rho Fcur c_i c_j u_i u_j v_i v_j tau) as H39.
    cbv zeta in H39.
    destruct H39 as [Hkesten _].
    exact Hkesten.
Qed.
