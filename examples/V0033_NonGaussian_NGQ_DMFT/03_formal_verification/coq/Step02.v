From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dirac_eval (M : nat) (inv_sM : R) (theta psi : Vec) : R :=
  inv_sM * dot M theta psi.

Theorem v0033_ngq_step02_dirac_and_kesten_step :
  forall (M : nat) (theta_pi theta_mu psi : Vec)
         (b_mu inv_sM sig_pi rho Delta Ract F k0 i_t gamma : R),
    sig_pi <> 0 ->
    ((b_mu + step02_dirac_eval M inv_sM theta_mu psi) -
       step02_dirac_eval M inv_sM theta_pi psi =
       b_mu + inv_sM * dot M (fun j => theta_mu j - theta_pi j) psi) /\
    (sig_pi ^ 2 *
       (F * rho * Delta + k0 * rho * Delta * Ract / sig_pi ^ 2) =
       sig_pi ^ 2 * (F * (rho * Delta)) +
       sig_pi ^ 2 * (k0 * (rho * Delta * Ract / sig_pi ^ 2))) /\
    ((i_t + gamma * rho * F) ^ 2 =
       i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros M theta_pi theta_mu psi b_mu inv_sM sig_pi rho Delta Ract F k0 i_t gamma Hsig.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - assert (Hdot : dot M (fun j => theta_mu j - theta_pi j) psi =
                   dot M theta_mu psi - dot M theta_pi psi).
    { unfold dot.
      assert (Hstep : sumN M (fun j => (theta_mu j - theta_pi j) * psi j) =
                      sumN M (fun j => theta_mu j * psi j - theta_pi j * psi j)).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite Hstep. rewrite sumN_minus. reflexivity. }
    unfold step02_dirac_eval.
    rewrite Hdot.
    ring.
  - assert (Hsig2 : sig_pi ^ 2 <> 0).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      intro Hzero.
      apply Rmult_integral in Hzero.
      destruct Hzero as [H0 | H0]; apply Hsig; exact H0. }
    field; repeat split; try exact Hsig2; try lra; try nra.
  - destruct (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                i_t gamma rho F 0 0 0 0 0 0 0) as [Hk _].
    simpl in Hk.
    exact Hk.
Qed.
