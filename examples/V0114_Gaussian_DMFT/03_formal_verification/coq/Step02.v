From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0114_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    forall (s : nat) (gamma eta_w eta_pi sig_pi rho Delta R_act psi : R),
    0 < sig_pi ->
    forall (phi : nat -> Vec) (w w_R : Vec) (s_next : nat) (Fw Fpi : nat -> R),
      (dirac_eval s
         (fun y1 : nat =>
            dirac_eval (S y1)
              (fun y2 : nat => gamma * INR y1 + eta_w * INR y2))
       = gamma * INR s + eta_w * INR (S s)) /\
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
           (dot N (fun j : nat => w_R j - w j) (phi s)
            + gamma * dot N w (phi s_next))) /\
      (eta_w / (INR B * sqrt (INR N)) * sumN B Fw
       = eta_w / sqrt (INR N) * (sumN B Fw / INR B)) /\
      (eta_pi / (INR B * sqrt (INR M)) * sumN B Fpi
       = eta_pi / sqrt (INR M) * (sumN B Fpi / INR B)) /\
      ((sqrt (INR B) * (eta_w / (INR B * sqrt (INR N))))
         * (sumN B Fw / sqrt (INR B))
       = eta_w / (INR B * sqrt (INR N)) * sumN B Fw) /\
      ((sqrt (INR B) * (eta_w / (INR B * sqrt (INR N))))
         * sqrt (INR B) * sqrt (INR N)
       = eta_w) /\
      (sig_pi ^ 2 * (rho * Delta * R_act * psi / sig_pi ^ 2)
       = rho * Delta * R_act * psi).
Proof.
  intros N M B HN HM HB s gamma eta_w eta_pi sig_pi rho Delta R_act psi Hsig phi w w_R s_next Fw Fpi.
  assert (HBN : INR B <> 0) by (apply Rgt_not_eq; lra).
  assert (HsNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
  assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
  assert (HsBpos : 0 < sqrt (INR B)) by (apply sqrt_lt_R0; lra).
  assert (HsNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; lra).
  assert (HsMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; lra).
  assert (HsBnz : sqrt (INR B) <> 0) by (apply Rgt_not_eq; lra).
  assert (HDN : INR B * sqrt (INR N) <> 0) by (apply Rgt_not_eq; nra).
  assert (HDM : INR B * sqrt (INR M) <> 0) by (apply Rgt_not_eq; nra).
  assert (Hsp : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
  assert (Hsp2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).

  repeat match goal with
  | |- _ /\ _ => split
  end.

  - exact (@eq06_dirac_embedding_elimination nat nat s
             (fun n : nat => S n)
             (fun (x y : nat) => gamma * INR x + eta_w * INR y)).

  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).

  - field;
      repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - field;
      repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - field;
      repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - set (sb := sqrt (INR B)).
    assert (Hsb_sq : sb * sb = INR B)
      by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb)
      by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsb_nz : sb <> 0)
      by (apply Rgt_not_eq; exact Hsb_pos).
    assert (Hsb2_nz : sb * sb <> 0)
      by (apply Rgt_not_eq; nra).
    rewrite <- Hsb_sq.
    field;
      repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - field;
      repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
