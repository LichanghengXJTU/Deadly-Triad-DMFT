From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0264_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next)))
  /\
  (forall (P : Param4) (M : nat) (b_pi b_mu : R) (psi_s : Vec),
      0 < INR M ->
      (b_mu + dot M (p4_mu P) psi_s / sqrt (INR M)) -
      (b_pi + dot M (p4_pi P) psi_s / sqrt (INR M)) =
      (b_mu - b_pi) +
        dot M (fun j => p4_mu P j - p4_pi P j) psi_s / sqrt (INR M))
  /\
  (forall (P : Param4) (N M : nat)
          (Bbatch eta_w eta_pi eta_f feta rho Delta R_act iac gamma fetap sig_pi : R)
          (phi_s psi_pi psi_eta : Vec),
      0 < Bbatch -> 0 < INR N -> 0 < INR M -> 0 < sig_pi ->
      ((eta_w / (Bbatch * sqrt (INR N))) * feta * rho * Delta *
          dot N (p4_w P) phi_s
       + (eta_pi / (Bbatch * sqrt (INR M))) * feta *
          force_pi sig_pi rho Delta R_act *
          dot M (p4_pi P) psi_pi
       + (eta_f / (Bbatch * sqrt (INR M))) *
          (iac + gamma * rho * feta - fetap) *
          dot M (p4_aux P) psi_eta)
      =
      (eta_w * feta * rho * Delta * dot N (p4_w P) phi_s /
          (Bbatch * sqrt (INR N))
       + eta_pi * feta * force_pi sig_pi rho Delta R_act *
          dot M (p4_pi P) psi_pi / (Bbatch * sqrt (INR M))
       + eta_f * (iac + gamma * rho * feta - fetap) *
          dot M (p4_aux P) psi_eta / (Bbatch * sqrt (INR M)))).

Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros P M b_pi b_mu psi_s HM.
    assert (Hlin :
      dot M (fun j => p4_mu P j - p4_pi P j) psi_s =
      dot M (p4_mu P) psi_s - dot M (p4_pi P) psi_s).
    { unfold dot.
      transitivity
        (sumN M (fun j => p4_mu P j * psi_s j - p4_pi P j * psi_s j)).
      - apply sumN_ext. intros j Hj. ring.
      - apply sumN_minus. }
    assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    rewrite Hlin.
    field; repeat split;
      try lra;
      try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - intros P N M Bbatch eta_w eta_pi eta_f feta rho Delta R_act iac gamma fetap sig_pi phi_s psi_pi psi_eta HB HN HM Hsig.
    assert (HsN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    field; repeat split;
      try lra;
      try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
