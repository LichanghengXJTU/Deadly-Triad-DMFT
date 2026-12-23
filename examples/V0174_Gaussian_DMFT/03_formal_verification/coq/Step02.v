From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0174_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (Bbatch N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (sig_pi eta_w eta_pi eta_mu rho Deltab R_act phis psis theta_pi theta_mu : R)
         (Fw_batch Fpi_batch : nat -> R)
         (Fvalw Fvalpi : R),
    0 < INR Bbatch ->
    0 < INR N ->
    0 < INR M ->
    sig_pi <> 0 ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\ sumN Bbatch (fun b => (eta_w / (INR Bbatch * sqrt (INR N))) * Fw_batch b)
        = (eta_w / (INR Bbatch * sqrt (INR N))) * sumN Bbatch Fw_batch
    /\ sumN Bbatch (fun b => (eta_pi / (INR Bbatch * sqrt (INR M))) * Fpi_batch b)
        = (eta_pi / (INR Bbatch * sqrt (INR M))) * sumN Bbatch Fpi_batch
    /\ force_pi sig_pi rho Deltab R_act = rho * Deltab * R_act / sig_pi ^ 2
    /\ (eta_w / (INR Bbatch * sqrt (INR N))) * (INR Bbatch * Fvalw)
        = (eta_w / sqrt (INR N)) * Fvalw
    /\ (eta_pi / (INR Bbatch * sqrt (INR M))) * (INR Bbatch * Fvalpi)
        = (eta_pi / sqrt (INR M)) * Fvalpi
    /\ (theta_pi + eta_mu * (theta_pi - theta_mu) - theta_mu
        = (1 + eta_mu) * (theta_pi - theta_mu)).
Proof.
  intros Y1 Y2 t1 t2 G Bbatch N M gamma phi w w_R s s_next
         sig_pi eta_w eta_pi eta_mu rho Deltab R_act phis psis theta_pi theta_mu
         Fw_batch Fpi_batch Fvalw Fvalpi HB HN HM Hsig.
  assert (HBnz : INR Bbatch <> 0).
  { intro H0. rewrite H0 in HB. lra. }
  assert (HsN : sqrt (INR N) <> 0).
  { apply Rgt_not_eq; apply sqrt_lt_R0; lra. }
  assert (HsM : sqrt (INR M) <> 0).
  { apply Rgt_not_eq; apply sqrt_lt_R0; lra. }
  assert (HBsN : INR Bbatch * sqrt (INR N) <> 0).
  { intro H0. apply Rmult_integral in H0. destruct H0 as [H0 | H0].
    - apply HBnz; exact H0.
    - apply HsN; exact H0. }
  assert (HBsM : INR Bbatch * sqrt (INR M) <> 0).
  { intro H0. apply Rmult_integral in H0. destruct H0 as [H0 | H0].
    - apply HBnz; exact H0.
    - apply HsM; exact H0. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - exact (sumN_scale_l Bbatch (eta_w / (INR Bbatch * sqrt (INR N))) Fw_batch).
  - exact (sumN_scale_l Bbatch (eta_pi / (INR Bbatch * sqrt (INR M))) Fpi_batch).
  - unfold force_pi; reflexivity.
  - field; repeat split; assumption.
  - field; repeat split; assumption.
  - ring.
Qed.
