From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0047_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma eta_w eta_pi rho Delta R_act B_r sig_pi : R)
         (phi : nat -> Vec) (psi : Vec) (w w_R : Vec)
         (p : Param3) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    (
      dirac_eval p
        (fun y1 : Param3 =>
           dirac_eval (p_w y1 0%nat)
             (fun y2 : R =>
                dot N (p_w y1) (p_pi y1)
                + dot N (p_mu y1) psi
                + y2))
      = dot N (p_w p) (p_pi p) + dot N (p_mu p) psi + p_w p 0%nat
    )
    /\
    (
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s)
           + gamma * dot N w (phi s_next))
    )
    /\
    (
      (eta_w / (B_r * sqrt (INR N))) * (rho * Delta * proj_V N phi (p_w p) s)
      + (eta_pi / (B_r * sqrt (INR M))) *
          (force_pi sig_pi rho Delta R_act * psi s)
      =
      (sqrt B_r * (eta_w / (B_r * sqrt (INR N)))) *
        ((rho * Delta * proj_V N phi (p_w p) s) / sqrt B_r)
      + (eta_pi * (force_pi sig_pi rho Delta R_act * psi s)) /
          (B_r * sqrt (INR M))
    ).
Proof.
  intros N M gamma eta_w eta_pi rho Delta R_act B_r sig_pi
         phi psi w w_R p s s_next HN HM HBr Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Param3 R p
              (fun y1 => p_w y1 0%nat)
              (fun y1 y2 => dot N (p_w y1) (p_pi y1)
                            + dot N (p_mu y1) psi + y2)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HBnz : B_r <> 0) by (intro Hz; lra).
    assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
    assert (HsB : sqrt B_r <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HBr).
    assert (HBN : B_r * sqrt (INR N) <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [Hz | Hz].
      - exact (HBnz Hz).
      - exact (HsN Hz). }
    assert (HBM : B_r * sqrt (INR M) <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [Hz | Hz].
      - exact (HBnz Hz).
      - exact (HsM Hz). }
    set (Fw := rho * Delta * proj_V N phi (p_w p) s).
    set (Fpi := force_pi sig_pi rho Delta R_act * psi s).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
