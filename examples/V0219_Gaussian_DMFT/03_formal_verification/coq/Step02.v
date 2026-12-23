From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0219_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat) (t0 : nat) (g : nat -> nat) (G : nat -> nat -> R)
         (gamma sig_pi etaw etap etaf rho Delta R_act i_src : R)
         (phi psi : nat -> Vec) (w w_R vtest : Vec) (P : Param4) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    (dirac_eval t0 (fun y1 => dirac_eval (g y1) (fun y2 => G y1 y2)) = G t0 (g t0))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                          gamma * dot N w (phi s_next)))
    /\ (dot M (fun j => p4_mu P j - p4_pi P j) (psi s) =
        dot M (p4_mu P) (psi s) - dot M (p4_pi P) (psi s))
    /\ ((etaw / (INR B * sqrt (INR N))) * (rho * Delta * dot N vtest (phi s)) =
        (etaw / INR B) * (rho * Delta * dot N vtest (phi s)) / sqrt (INR N))
    /\ ((etap / (INR B * sqrt (INR M))) *
         ((1 + dot M (p4_aux P) (psi s) / sqrt (INR M)) *
          force_pi sig_pi rho Delta R_act * dot M vtest (psi s)) =
        (etap / INR B) *
         ((1 + dot M (p4_aux P) (psi s) / sqrt (INR M)) *
          force_pi sig_pi rho Delta R_act * dot M vtest (psi s)) / sqrt (INR M))
    /\ ((etaf / (INR B * sqrt (INR M))) *
         ((i_src + gamma * rho * (1 + dot M (p4_aux P) (psi s) / sqrt (INR M))
                 - (1 + dot M (p4_aux P) (psi s_next) / sqrt (INR M))) *
          dot M vtest (psi s_next)) =
        (etaf / INR B) *
         ((i_src + gamma * rho * (1 + dot M (p4_aux P) (psi s) / sqrt (INR M))
                 - (1 + dot M (p4_aux P) (psi s_next) / sqrt (INR M))) *
          dot M vtest (psi s_next)) / sqrt (INR M)).
Proof.
  intros N M B t0 g G gamma sig_pi etaw etap etaf rho Delta R_act i_src
         phi psi w w_R vtest P s s_next HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t0 g G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold dot. rewrite <- sumN_minus. apply sumN_ext. intros j Hj. ring.
  - field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
