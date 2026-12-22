From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0096_ngq_step02_dirac_and_kesten_step :
  forall (a_w a_pi a_mu dw dpi Jw Jpi Jmu : R)
         (rhoVal DeltaVal fstarVal FtrVal RactVal sigpi : R)
         (i_t gamma rho F c_i u_i v_i : R),
    sigpi <> 0 ->
    dirac_eval (a_w + dw)
      (fun wn =>
        dirac_eval (a_pi + dpi)
          (fun pn =>
            dirac_eval a_mu
              (fun mn => exp (Jw * wn + Jpi * pn + Jmu * mn))))
    = exp (Jw * (a_w + dw) + Jpi * (a_pi + dpi) + Jmu * a_mu)
    /\
    (1 * fstarVal * (rhoVal * DeltaVal) = fstarVal * rhoVal * DeltaVal)
    /\
    (FtrVal * (rhoVal * DeltaVal * RactVal / (sigpi * sigpi))
      = FtrVal * rhoVal * DeltaVal * RactVal / (sigpi * sigpi))
    /\
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2)
    /\
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
      (c_i + u_i) * i_t
      + ((c_i + u_i) * gamma * rho + v_i * i_t) * F
      + (v_i * gamma * rho) * F ^ 2).
Proof.
  intros a_w a_pi a_mu dw dpi Jw Jpi Jmu
         rhoVal DeltaVal fstarVal FtrVal RactVal sigpi
         i_t gamma rho F c_i u_i v_i Hsig.
  pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                i_t gamma rho F c_i 0 u_i 0 v_i 0 0) as H39.
  cbv zeta in H39.
  destruct H39 as [HF [Hci [Hij Hsuper]]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold dirac_eval. cbn. reflexivity.
  - ring.
  - assert (Hsig2 : sigpi * sigpi <> 0)
      by (intro Hzero; apply Hsig; nra).
    field; repeat split; try lra; try nra; try assumption.
  - exact HF.
  - exact Hci.
Qed.
