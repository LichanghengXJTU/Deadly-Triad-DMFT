From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0015_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
  /\
  (forall (Bbatch N M : nat) (eta_w eta_pi eta_f : R)
          (fetaS fstar rhoB Deltab rsphi Ract rspi sigpi
           iSprime gammaB fetaSp rspsi : R),
      0 < INR Bbatch ->
      0 < INR N ->
      0 < INR M ->
      0 < sigpi ->
      (eta_w / (INR Bbatch * sqrt (INR N))) * fetaS * rhoB * Deltab * rsphi
        = eta_w * fetaS * rhoB * Deltab * rsphi /
        (INR Bbatch * sqrt (INR N))
      /\
      (eta_pi / (INR Bbatch * sqrt (INR M))) * fstar *
          force_pi sigpi rhoB Deltab Ract * rspi
        = eta_pi * fstar * rhoB * Deltab * Ract * rspi /
          (INR Bbatch * sqrt (INR M) * sigpi ^ 2)
      /\
      (eta_f / (INR Bbatch * sqrt (INR M))) *
          (iSprime + gammaB * rhoB * fetaS - fetaSp) * rspsi
        = eta_f * (iSprime + gammaB * rhoB * fetaS - fetaSp) * rspsi /
          (INR Bbatch * sqrt (INR M))).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros Bbatch N M eta_w eta_pi eta_f fetaS fstar rhoB Deltab
           rsphi Ract rspi sigpi iSprime gammaB fetaSp rspsi
           HB HN HM Hsig.
    assert (HsNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    assert (Hsig2pos : 0 < sigpi ^ 2) by nra.
    repeat match goal with |- _ /\ _ => split end.
    + field;
        (repeat match goal with |- _ /\ _ => split end);
        try lra; try nra;
        try (apply Rgt_not_eq; lra);
        try (apply Rgt_not_eq; nra).
    + unfold force_pi;
        field;
        (repeat match goal with |- _ /\ _ => split end);
        try lra; try nra;
        try (apply Rgt_not_eq; lra);
        try (apply Rgt_not_eq; nra).
    + field;
        (repeat match goal with |- _ /\ _ => split end);
        try lra; try nra;
        try (apply Rgt_not_eq; lra);
        try (apply Rgt_not_eq; nra).
Qed.
