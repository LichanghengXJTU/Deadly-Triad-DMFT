From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (eta_w : R) (B N : nat) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition Step02_cpi (eta_pi : R) (B M : nat) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition Step02_Fw (N : nat) (phi_s : Vec) (fstar rho delta : R) : R :=
  fstar * rho * delta * sumN N phi_s.

Definition Step02_Fpi (sig_pi kzero rho delta ract : R) : R :=
  kzero * force_pi sig_pi rho delta ract.

Theorem v0160_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma eta_w eta_pi eta_mu sig_pi sig_mu : R)
         (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (fstar rho delta ract kzero theta_pi theta_mu : R)
         (Y1 Y2 : Type) (target : Y1) (step_next : Y1 -> Y2)
         (G : Y1 -> Y2 -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    sig_mu <> 0 ->
    (dirac_eval target
       (fun y1 => dirac_eval (step_next y1) (fun y2 => G y1 y2))
       = G target (step_next target)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (Step02_cw eta_w B N * Step02_Fw N (phi s) fstar rho delta +
     Step02_cpi eta_pi B M * Step02_Fpi sig_pi kzero rho delta ract +
     eta_mu * (theta_pi - theta_mu)
       = eta_w * fstar * rho * delta * sumN N (phi s) /
           (INR B * sqrt (INR N)) +
         eta_pi * kzero * (rho * delta * ract / (sig_pi ^ 2)) /
           (INR B * sqrt (INR M)) +
         eta_mu * (theta_pi - theta_mu)).
Proof.
  intros N M B gamma eta_w eta_pi eta_mu sig_pi sig_mu
         phi w w_R s s_next fstar rho delta ract kzero theta_pi theta_mu
         ty1 ty2 target step_next G HN HM HB HsigPi HsigMu.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination target step_next G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsN : sqrt (INR N) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
    assert (HsM : sqrt (INR M) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
    assert (HBn : INR B <> 0) by lra.
    assert (HdenN : INR B * sqrt (INR N) <> 0).
    { intro H0. apply Rmult_integral in H0.
      destruct H0 as [H0 | H0].
      - apply HBn; exact H0.
      - apply HsN; exact H0. }
    assert (HdenM : INR B * sqrt (INR M) <> 0).
    { intro H0. apply Rmult_integral in H0.
      destruct H0 as [H0 | H0].
      - apply HBn; exact H0.
      - apply HsM; exact H0. }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      intro H0. apply Rmult_integral in H0.
      destruct H0 as [H0 | H0].
      - apply HsigPi; exact H0.
      - apply HsigPi; exact H0. }
    assert (HdenM_sig : (INR B * sqrt (INR M)) * sig_pi ^ 2 <> 0).
    { intro H0. apply Rmult_integral in H0.
      destruct H0 as [H0 | H0].
      - apply HdenM; exact H0.
      - apply Hsig2; exact H0. }
    unfold Step02_cw, Step02_cpi, Step02_Fw, Step02_Fpi, force_pi.
    field; repeat match goal with |- _ /\ _ => split end;
      try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
