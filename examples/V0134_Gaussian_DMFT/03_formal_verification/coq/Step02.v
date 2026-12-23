From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0134_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (M B : nat) (eta_w eta_pi : R) (P : Param3) (psi : Vec)
         (sig_pi rho Delta k0 Rres : R) (j : nat)
         (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR B)
         (Hsig_pi : 0 < sig_pi),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
     G t1 (t2 t1))
  /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
        (dot N (fun i => w_R i - w i) (phi s) +
         gamma * dot N w (phi s_next)))
  /\ (INR B * (eta_w / (INR B * sqrt (INR N))) =
        eta_w / sqrt (INR N))
  /\ (INR B * (eta_pi / (INR B * sqrt (INR M))) =
        eta_pi / sqrt (INR M))
  /\ (dot M (fun i => p_pi P i - p_mu P i) psi =
        dot M (p_pi P) psi - dot M (p_mu P) psi)
  /\ ((eta_w / sqrt (INR B * INR N)) ^ 2
      - INR B * (eta_w / (INR B * sqrt (INR N))) ^ 2
      + (INR B * (eta_w / (INR B * sqrt (INR N))) *
           (rho * Delta * phi s j)
         - eta_w * (rho * Delta * phi s j) / sqrt (INR N))
      + (INR B * (eta_pi / (INR B * sqrt (INR M))) *
           ((k0 * rho * Delta * Rres * psi j) / (sig_pi ^ 2))
         - eta_pi * ((k0 * rho * Delta * Rres * psi j) / (sig_pi ^ 2)) /
           sqrt (INR M)) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next
         M B eta_w eta_pi P psi sig_pi rho Delta k0 Rres j
         HN HM HB Hsig_pi.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsqrtN : 0 < sqrt (INR N)).
    { apply sqrt_lt_R0; lra. }
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (HsqrtM : 0 < sqrt (INR M)).
    { apply sqrt_lt_R0; lra. }
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold dot.
    rewrite <- sumN_minus.
    apply sumN_ext.
    intros i Hi.
    ring.
  - set (Fw := rho * Delta * phi s j).
    set (Fpi := (k0 * rho * Delta * Rres * psi j) / (sig_pi ^ 2)).
    assert (Hsqrt : sqrt (INR B * INR N) =
                   sqrt (INR B) * sqrt (INR N)).
    { first [ apply sqrt_mult; lra
            | symmetry; apply sqrt_mult; lra ]. }
    rewrite Hsqrt.
    set (sb := sqrt (INR B)).
    set (sn := sqrt (INR N)).
    set (sm := sqrt (INR M)).
    assert (Hsb2 : sb * sb = INR B).
    { unfold sb; apply sqrt_sqrt; lra. }
    assert (Hsbpos : 0 < sb).
    { unfold sb; apply sqrt_lt_R0; lra. }
    assert (Hsnpos : 0 < sn).
    { unfold sn; apply sqrt_lt_R0; lra. }
    assert (Hsmpos : 0 < sm).
    { unfold sm; apply sqrt_lt_R0; lra. }
    rewrite <- Hsb2.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
