From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (etaw : R) (N B : nat) : R :=
  etaw / (INR B * sqrt (INR N)).

Definition step02_cpi (etapi : R) (M B : nat) : R :=
  etapi / (INR B * sqrt (INR M)).

Definition step02_ceta (etaf : R) (M B : nat) : R :=
  etaf / (INR B * sqrt (INR M)).

Definition step02_Fw (feta rho Delta : R) : R :=
  feta * rho * Delta.

Definition step02_Fpi (fstar rho Delta Ract sigpi : R) : R :=
  fstar * rho * Delta * Ract / (sigpi ^ 2).

Definition step02_Feta (indval gamma rho feta fetap : R) : R :=
  indval + gamma * rho * feta - fetap.

Definition step02_Delta
    (N : nat) (w : Vec) (phi : nat -> Vec) (s s_next : nat)
    (r gamma : R) : R :=
  r + gamma * (dot N w (phi s_next) / sqrt (INR N))
    - (dot N w (phi s) / sqrt (INR N)).

Theorem v0130_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
    (N M B : nat) (P : Param4) (phi : nat -> Vec) (w w_R : Vec)
    (s s_next : nat)
    (hN : 0 < INR N) (hM : 0 < INR M) (hB : 0 < INR B)
    (gamma etaw etapi etaf sigpi feta fstar rho Delta Ract indval fetap
     phib psib psipb r_delta : R)
    (hsig : sigpi <> 0),
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next
          - proj_V N phi w s
        = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s)
             + gamma * dot N w (phi s_next)))
    /\ ((sqrt (INR B) * step02_cw etaw N B) *
          (sqrt (INR B) * (step02_Fw feta rho Delta * phib))
        = (etaw / sqrt (INR N)) *
          (step02_Fw feta rho Delta * phib))
    /\ ((sqrt (INR B) * step02_cpi etapi M B) *
          (sqrt (INR B) *
             (step02_Fpi fstar rho Delta Ract sigpi * psib))
        = (etapi / sqrt (INR M)) *
          (step02_Fpi fstar rho Delta Ract sigpi * psib))
    /\ ((sqrt (INR B) * step02_ceta etaf M B) *
          (sqrt (INR B) *
             (step02_Feta indval gamma rho feta fetap * psipb))
        = (etaf / sqrt (INR M)) *
          (step02_Feta indval gamma rho feta fetap * psipb))
    /\ (step02_Delta N (p4_w P) phi s s_next r_delta gamma
        = r_delta +
          (gamma * dot N (p4_w P) (phi s_next)
             - dot N (p4_w P) (phi s)) / sqrt (INR N)).
Proof.
  intros Y1 Y2 t1 t2 G N M B P phi w w_R s s_next hN hM hB
         gamma etaw etapi etaf sigpi feta fstar rho Delta Ract indval fetap
         phib psib psipb r_delta hsig.
  repeat match goal with |- _ /\ _ => split end.

  - apply eq06_dirac_embedding_elimination.

  - apply eq03_v0001_td_residual_decomp.
    exact hN.

  - unfold step02_cw, step02_Fw.
    set (sb := sqrt (INR B)).
    set (sN := sqrt (INR N)).
    assert (Hsb2 : sb * sb = INR B) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsbnz : sb <> 0) by
      (unfold sb; apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HsNnz : sN <> 0) by
      (unfold sN; apply Rgt_not_eq, sqrt_lt_R0; lra).
    rewrite <- Hsb2.
    field;
      repeat match goal with |- _ /\ _ => split end;
      try lra; try nra; try assumption;
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - unfold step02_cpi, step02_Fpi.
    set (sb := sqrt (INR B)).
    set (sM := sqrt (INR M)).
    assert (Hsb2 : sb * sb = INR B) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsbnz : sb <> 0) by
      (unfold sb; apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HsMnz : sM <> 0) by
      (unfold sM; apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hsig2 : sigpi ^ 2 <> 0) by (intro H0; apply hsig; nra).
    rewrite <- Hsb2.
    field;
      repeat match goal with |- _ /\ _ => split end;
      try lra; try nra; try assumption;
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - unfold step02_ceta, step02_Feta.
    set (sb := sqrt (INR B)).
    set (sM := sqrt (INR M)).
    assert (Hsb2 : sb * sb = INR B) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsbnz : sb <> 0) by
      (unfold sb; apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HsMnz : sM <> 0) by
      (unfold sM; apply Rgt_not_eq, sqrt_lt_R0; lra).
    rewrite <- Hsb2.
    field;
      repeat match goal with |- _ /\ _ => split end;
      try lra; try nra; try assumption;
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - unfold step02_Delta.
    field;
      repeat match goal with |- _ /\ _ => split end;
      try lra; try nra; try assumption;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
