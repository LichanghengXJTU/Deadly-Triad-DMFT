From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0072_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (B sig_pi eta_w eta_pi eta_mu kc ka rho Delta R_act phi0 psi0 : R),
    0 < INR N ->
    0 < INR M ->
    B <> 0 ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\ ((eta_w / (B * sqrt (INR N))) * (kc * rho * Delta * phi0) =
        eta_w * kc * rho * Delta * phi0 / (B * sqrt (INR N)))
    /\ ((eta_pi / (B * sqrt (INR M))) * (ka * force_pi sig_pi rho Delta R_act * psi0) =
        eta_pi * ka * rho * Delta * R_act * psi0 / (B * sqrt (INR M) * sig_pi ^ 2))
    /\ (eta_mu = 0 -> eta_mu / (B * sqrt (INR M)) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         B sig_pi eta_w eta_pi eta_mu kc ka rho Delta R_act phi0 psi0
         HN HM HB Hsig.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsqrtN : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HdenN : B * sqrt (INR N) <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [HB0 | HsN0].
      - exact (HB HB0).
      - exact (HsqrtN HsN0). }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - assert (HsqrtM : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HBM : B * sqrt (INR M) <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [HB0 | HsM0].
      - exact (HB HB0).
      - exact (HsqrtM HsM0). }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      intro Hz. apply Rmult_integral in Hz. destruct Hz as [H0 | H0].
      - exact (Hsig H0).
      - exact (Hsig H0). }
    assert (HdenM : B * sqrt (INR M) * sig_pi ^ 2 <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [HBM0 | Hs20].
      - exact (HBM HBM0).
      - exact (Hsig2 Hs20). }
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - intros Heq. rewrite Heq. unfold Rdiv. rewrite Rmult_0_l. reflexivity.
Qed.
