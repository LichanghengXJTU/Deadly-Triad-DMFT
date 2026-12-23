From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0169_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma sig_pi rho Delta R_act f_eta iP f_etaP psiP
          eta_w eta_pi eta_f eta_mu theta_pi theta_mu Bbatch : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    Bbatch <> 0 ->
    dirac_eval s (fun y1 => dirac_eval (proj_V N phi w y1) (fun y2 => y2)) =
      proj_V N phi w s
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)))
    /\
    (Bbatch * (eta_w / (Bbatch * sqrt (INR N))) * f_eta * rho * Delta *
       proj_V N phi w s
     + Bbatch * (eta_pi / (Bbatch * sqrt (INR M))) *
       force_pi sig_pi rho Delta R_act
     + eta_mu * (theta_pi - theta_mu)
     + Bbatch * (eta_f / (Bbatch * sqrt (INR M))) *
       (iP + gamma * rho * f_eta - f_etaP) * psiP
     =
       (eta_w / sqrt (INR N)) * f_eta * rho * Delta * proj_V N phi w s
     + (eta_pi / sqrt (INR M)) * force_pi sig_pi rho Delta R_act
     + eta_mu * (theta_pi - theta_mu)
     + (eta_f / sqrt (INR M)) *
       (iP + gamma * rho * f_eta - f_etaP) * psiP).
Proof.
  intros N M gamma sig_pi rho Delta R_act f_eta iP f_etaP psiP
         eta_w eta_pi eta_f eta_mu theta_pi theta_mu Bbatch phi w w_R s s_next
         HN HM HB.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination
             s (fun y => proj_V N phi w y) (fun _ y2 => y2)).
  - exact (eq03_v0001_td_residual_decomp
             N gamma phi w w_R s s_next HN).
  - assert (HsN : sqrt (INR N) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0; lra. }
    assert (HsM : sqrt (INR M) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0; lra. }
    assert (HBHsN : Bbatch * sqrt (INR N) <> 0).
    { intro Hzero.
      destruct (Rmult_integral _ _ Hzero) as [H1 | H2].
      - apply HB; exact H1.
      - apply HsN; exact H2. }
    assert (HBHsM : Bbatch * sqrt (INR M) <> 0).
    { intro Hzero.
      destruct (Rmult_integral _ _ Hzero) as [H1 | H2].
      - apply HB; exact H1.
      - apply HsM; exact H2. }
    assert (HsNHB : sqrt (INR N) * Bbatch <> 0).
    { rewrite Rmult_comm. exact HBHsN. }
    assert (HsMHB : sqrt (INR M) * Bbatch <> 0).
    { rewrite Rmult_comm. exact HBHsM. }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
