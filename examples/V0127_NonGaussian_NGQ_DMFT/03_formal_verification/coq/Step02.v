From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0127_ngq_step02_dirac_and_kesten_step :
  forall (B : nat)
         (F_cur rho Delta R_act sig_pi2 feta gamma alpha_w alpha_pi
          i_t F_N : R)
         (p : Param4)
         (phi psi : nat -> Vec)
         (w_next theta_pi_next : Vec)
         (F_w F_pi : nat -> R),
    0 < sig_pi2 ->
    (forall b, (b < B)%nat -> F_w b = F_cur * (rho * Delta)) ->
    (forall b, (b < B)%nat ->
       F_pi b = feta * (rho * Delta * R_act / sig_pi2)) ->
    (forall j,
       w_next j = p4_w p j + alpha_w * sumN B (fun b => F_w b * phi b j)) ->
    (forall j,
       theta_pi_next j = p4_pi p j + alpha_pi * sumN B (fun b => F_pi b * psi b j)) ->
    ((forall j,
        w_next j =
          p4_w p j
          + alpha_w * (F_cur * (rho * Delta))
              * sumN B (fun b => phi b j)) /\
     (forall j,
        theta_pi_next j =
          p4_pi p j
          + alpha_pi * feta * (rho * Delta * R_act / sig_pi2)
              * sumN B (fun b => psi b j)) /\
     ((i_t + gamma * rho * F_N)^2 =
        i_t^2 + 2 * gamma * i_t * rho * F_N
        + (gamma^2) * (rho^2) * (F_N^2))).
Proof.
  intros B F_cur rho Delta R_act sig_pi2 feta gamma alpha_w alpha_pi
         i_t F_N p phi psi w_next theta_pi_next F_w F_pi
         Hsig Hw_force Hpi_force Hw_next Hpi_next.
  pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                i_t gamma rho F_N 0 0 0 0 0 0 0) as H39.
  cbv zeta in H39.
  destruct H39 as [HF _].
  repeat split.
  - intros j.
    rewrite Hw_next.
    assert (Hsum :
      sumN B (fun b => F_w b * phi b j) =
      (F_cur * (rho * Delta)) * sumN B (fun b => phi b j)).
    { transitivity
          (sumN B (fun b => (F_cur * (rho * Delta)) * phi b j)).
      - apply sumN_ext. intros b Hb.
        rewrite (Hw_force b Hb). reflexivity.
      - apply sumN_scale_l. }
    rewrite Hsum. ring.
  - intros j.
    rewrite Hpi_next.
    assert (Hsum :
      sumN B (fun b => F_pi b * psi b j) =
      (feta * (rho * Delta * R_act / sig_pi2))
        * sumN B (fun b => psi b j)).
    { transitivity
          (sumN B
             (fun b => (feta * (rho * Delta * R_act / sig_pi2))
                         * psi b j)).
      - apply sumN_ext. intros b Hb.
        rewrite (Hpi_force b Hb). reflexivity.
      - apply sumN_scale_l. }
    rewrite Hsum.
    set (q := rho * Delta * R_act / sig_pi2).
    ring.
  - exact HF.
Qed.
