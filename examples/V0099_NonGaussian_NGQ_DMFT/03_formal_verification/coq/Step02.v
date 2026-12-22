From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dirac_eval (N : nat) (a coeff : Vec) : R := dot N coeff a.

Theorem v0099_ngq_step02_dirac_and_kesten_step :
  forall (x_next x dx coeff : Vec)
         (Fstep inext gamma rho Delta Ftrace : R)
         (i_t c_i c_j u_i u_j v_i v_j F tau : R),
    (forall j, (j < 3)%nat -> x_next j = x j + dx j) ->
    gamma <> 0 ->
    rho <> 0 ->
    Ftrace = (Fstep - inext) / (gamma * rho) ->
    step02_dirac_eval 3 (fun j => x_next j - (x_next j - x j - dx j)) coeff
      = step02_dirac_eval 3 x_next coeff
    /\ (Ftrace * rho * Delta = (Fstep - inext) * Delta / gamma)
    /\ ((i_t + gamma * rho * F) ^ 2 =
        i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)).
Proof.
  intros x_next x dx coeff Fstep inext gamma rho Delta Ftrace
         i_t c_i c_j u_i u_j v_i v_j F tau
         Hnext Hgamma Hrho HFtrace.
  repeat match goal with |- _ /\ _ => split end.
  - unfold step02_dirac_eval, dot.
    apply sumN_ext.
    intros j Hj.
    assert (Hxj : x_next j - (x_next j - x j - dx j) = x_next j).
    { specialize (Hnext j Hj). lra. }
    rewrite Hxj.
    reflexivity.
  - rewrite HFtrace.
    assert (Hgr : gamma * rho <> 0).
    { intro Hzero.
      destruct (Rmult_integral gamma rho Hzero) as [Hg | Hr].
      - apply Hgamma; exact Hg.
      - apply Hrho; exact Hr. }
    field.
    repeat split; try assumption; try lra; try nra.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_t gamma rho F c_i c_j u_i u_j v_i v_j tau) as H39.
    cbv zeta in H39.
    destruct H39 as [HF _].
    exact HF.
Qed.
