From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.

Open Scope R_scope.

Theorem v0211_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (B_batch eta_w eta_pi eta_f : R)
         (gamma sig_pi sig_mu : R)
         (phi : nat -> Vec)
         (w w_R : Vec)
         (s s_next : nat)
         (p : Param4)
         (rho Delta R_act i_src kc : R)
         (psi_s psi_sp : Vec),
    (0 < INR N) ->
    (0 < INR M) ->
    B_batch <> 0 ->
    sig_pi <> 0 ->
    (
      (dirac_eval s
        (fun y1 : nat =>
           dirac_eval (p4_mu p y1)
             (fun y2 : R =>
                y2 + proj_V N phi (p4_w p) y1 + dot M (p4_pi p) psi_s))
       = p4_mu p s + proj_V N phi (p4_w p) s + dot M (p4_pi p) psi_s)
      /\
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
           (dot N (fun j => w_R j - w j) (phi s)
            + gamma * dot N w (phi s_next)))
      /\
      ((eta_w / (B_batch * sqrt (INR N))) *
         (kc * rho * Delta * dot N (p4_w p) (phi s))
       + (eta_pi / (B_batch * sqrt (INR M))) *
         (force_pi sig_pi rho Delta R_act * dot M (p4_pi p) psi_s)
       + (eta_f / (B_batch * sqrt (INR M))) *
         (i_src
          + gamma * rho *
              (1 + dot M (p4_aux p) psi_s / sqrt (INR M))
          - (1 + dot M (p4_aux p) psi_sp / sqrt (INR M)))
       = eta_w * (kc * rho * Delta * dot N (p4_w p) (phi s)) /
           (B_batch * sqrt (INR N))
         + eta_pi *
           (force_pi sig_pi rho Delta R_act * dot M (p4_pi p) psi_s) /
           (B_batch * sqrt (INR M))
         + eta_f *
           (i_src
            + gamma * rho *
                (1 + dot M (p4_aux p) psi_s / sqrt (INR M))
            - (1 + dot M (p4_aux p) psi_sp / sqrt (INR M))) /
           (B_batch * sqrt (INR M)))
    ).
Proof.
  intros N M B_batch eta_w eta_pi eta_f gamma sig_pi sig_mu
         phi w w_R s s_next p rho Delta R_act i_src kc psi_s psi_sp
         HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination s (p4_mu p)
             (fun (y1 : nat) (y2 : R) =>
                y2 + proj_V N phi (p4_w p) y1
                + dot M (p4_pi p) psi_s)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsqrtN : sqrt (INR N) <> 0).
    { apply Rgt_not_eq; apply sqrt_lt_R0; lra. }
    assert (HsqrtM : sqrt (INR M) <> 0).
    { apply Rgt_not_eq; apply sqrt_lt_R0; lra. }
    assert (HBN : B_batch * sqrt (INR N) <> 0).
    { intro H0.
      apply Rmult_integral in H0.
      destruct H0 as [H1 | H1];
        [apply HB | apply HsqrtN]; exact H1. }
    assert (HBM : B_batch * sqrt (INR M) <> 0).
    { intro H0.
      apply Rmult_integral in H0.
      destruct H0 as [H1 | H1];
        [apply HB | apply HsqrtM]; exact H1. }
    assert (HsqrtN2 : sqrt (INR N) ^ 2 <> 0).
    { intro H0.
      assert (Hmul : sqrt (INR N) * sqrt (INR N) = 0) by nra.
      apply Rmult_integral in Hmul.
      destruct Hmul as [H1 | H1]; contradiction. }
    assert (HsqrtM2 : sqrt (INR M) ^ 2 <> 0).
    { intro H0.
      assert (Hmul : sqrt (INR M) * sqrt (INR M) = 0) by nra.
      apply Rmult_integral in Hmul.
      destruct Hmul as [H1 | H1]; contradiction. }
    assert (HBN2 : B_batch * sqrt (INR N) ^ 2 <> 0).
    { intro H0.
      apply Rmult_integral in H0.
      destruct H0 as [H1 | H1];
        [apply HB | apply HsqrtN2]; exact H1. }
    assert (HBM2 : B_batch * sqrt (INR M) ^ 2 <> 0).
    { intro H0.
      apply Rmult_integral in H0.
      destruct H0 as [H1 | H1];
        [apply HB | apply HsqrtM2]; exact H1. }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro H0.
      assert (Hmul : sig_pi * sig_pi = 0) by nra.
      apply Rmult_integral in Hmul.
      destruct Hmul as [H1 | H1]; contradiction. }
    field; repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
