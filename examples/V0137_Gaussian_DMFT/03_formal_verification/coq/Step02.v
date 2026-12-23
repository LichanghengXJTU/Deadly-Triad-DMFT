From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0137_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (t1 : nat) (t2 : nat -> nat) (Gfun : nat -> nat -> R)
         (gamma eta_w eta_pi bscale sig_pi k_c rho delta r_act : R)
         (phi : nat -> Vec) (w w_R theta_pi psi : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < bscale ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => Gfun y1 y2)) =
       Gfun t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (sqrt bscale * (sqrt bscale * (eta_w / (bscale * sqrt (INR N)))) *
       (k_c * rho * delta * dot N w (phi s)) +
     bscale * (eta_pi / (bscale * sqrt (INR M))) *
       (force_pi sig_pi rho delta r_act * dot M theta_pi psi) =
     eta_w * (k_c * rho * delta * dot N w (phi s)) / sqrt (INR N) +
     eta_pi * (force_pi sig_pi rho delta r_act * dot M theta_pi psi) /
       sqrt (INR M)).
Proof.
  intros N M t1 t2 Gfun gamma eta_w eta_pi bscale sig_pi k_c rho delta r_act
         phi w w_R theta_pi psi s s_next HN HM Hb Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t1 t2 Gfun).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    assert (Hb_sqrt : sqrt bscale * sqrt bscale = bscale).
    { apply sqrt_sqrt. lra. }
    assert (Hkw :
      sqrt bscale * (sqrt bscale * (eta_w / (bscale * sqrt (INR N)))) =
      eta_w / sqrt (INR N)).
    { rewrite <- Rmult_assoc. rewrite Hb_sqrt.
      field; repeat split; try lra; try nra; try assumption;
        try (apply Rgt_not_eq, sqrt_lt_R0; lra). }
    assert (Hcp :
      bscale * (eta_pi / (bscale * sqrt (INR M))) =
      eta_pi / sqrt (INR M)).
    { field; repeat split; try lra; try nra; try assumption;
        try (apply Rgt_not_eq, sqrt_lt_R0; lra). }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro H0. apply Hsig. nra. }
    assert (HNs : sqrt (INR N) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0. lra. }
    assert (HMs : sqrt (INR M) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0. lra. }
    rewrite Hkw, Hcp.
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
