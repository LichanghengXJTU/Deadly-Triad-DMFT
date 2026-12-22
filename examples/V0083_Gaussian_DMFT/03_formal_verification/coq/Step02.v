From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0083_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat) (gamma eta_w eta_pi c_w c_pi : R)
         (sig_pi : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (rho Delta Ract : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    0 < sig_pi ->
    c_w = eta_w / (INR Bbatch * sqrt (INR N)) ->
    c_pi = eta_pi / (INR Bbatch * sqrt (INR M)) ->
    dirac_eval N (fun n => dirac_eval w (fun w' => dot N w' (phi s))) =
      dot N w (phi s) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next))) /\
    (sumN Bbatch (fun b =>
        c_pi * force_pi sig_pi (rho b) (Delta b) (Ract b)) =
      (c_pi / sig_pi ^ 2) *
        sumN Bbatch (fun b => rho b * Delta b * Ract b)) /\
    (c_w * (INR Bbatch * sqrt (INR N)) = eta_w) /\
    (c_pi * (INR Bbatch * sqrt (INR M)) = eta_pi).
Proof.
  intros N M Bbatch gamma eta_w eta_pi c_w c_pi sig_pi phi w w_R s s_next rho Delta Ract
         HN HM HB Hsig Hcw Hcp.
  assert (HBN : INR Bbatch * sqrt (INR N) <> 0).
  { apply Rgt_not_eq.
    apply Rmult_lt_0_compat.
    - exact HB.
    - apply sqrt_lt_R0; exact HN. }
  assert (HBM : INR Bbatch * sqrt (INR M) <> 0).
  { apply Rgt_not_eq.
    apply Rmult_lt_0_compat.
    - exact HB.
    - apply sqrt_lt_R0; exact HM. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat Vec N
             (fun _ : nat => w)
             (fun _ (w' : Vec) => dot N w' (phi s))).
  - apply eq03_v0001_td_residual_decomp; assumption.
  - rewrite <- sumN_scale_l.
    apply sumN_ext.
    intros b Hb.
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - rewrite Hcw.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - rewrite Hcp.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
