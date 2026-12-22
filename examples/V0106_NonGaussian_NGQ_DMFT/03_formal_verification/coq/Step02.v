From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0106_ngq_step02_dirac_and_kesten_step :
  forall (N M : nat)
         (rho Delta Ract sig_pi f_eta F_tr phiv psiv : R)
         (i_ext gamma F : R),
    sqrt (INR N) <> 0 ->
    sqrt (INR M) <> 0 ->
    sig_pi <> 0 ->
    let step02_d_val := @dirac_eval in
    (f_eta * (rho * Delta) * phiv / sqrt (INR N) +
     F_tr * (rho * Delta * Ract / sig_pi ^ 2) * psiv / sqrt (INR M)
     =
     f_eta * rho * Delta * phiv / sqrt (INR N) +
     F_tr * rho * Delta * Ract * psiv / (sig_pi ^ 2 * sqrt (INR M)))
    /\
    ((i_ext + gamma * rho * F) ^ 2 =
     i_ext ^ 2 + 2 * gamma * i_ext * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros N M rho Delta Ract sig_pi f_eta F_tr phiv psiv i_ext gamma F HsN HsM Hsig.
  simpl.
  split.
  - assert (HIN : INR N <> 0).
    { intro Hc. apply HsN. rewrite Hc. apply sqrt_0. }
    assert (HIM : INR M <> 0).
    { intro Hc. apply HsM. rewrite Hc. apply sqrt_0. }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { apply pow_nonzero. exact Hsig. }
    field; repeat split; try assumption; try lra.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_ext gamma rho F 0 0 0 0 0 0 0) as H39.
    simpl in H39.
    destruct H39 as [Hsq _].
    exact Hsq.
Qed.
