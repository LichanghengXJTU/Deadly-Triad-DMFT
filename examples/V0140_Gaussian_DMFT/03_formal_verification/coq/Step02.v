From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0140_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma sig_pi etaw etapi etaf etamu k0 rho Delta Ract isrc f_eta f_etap : R)
         (phi : nat -> Vec) (w w_R : Vec) (X : Param4)
         (s s_next t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next)))
    /\
    ((etaw / (INR B * sqrt (INR N))) *
       (k0 * rho * Delta * dot N (p4_w X) (phi s)) +
     (etapi / (INR B * sqrt (INR M))) *
       (f_eta * rho * Delta * Ract * dot M (p4_pi X) (phi s) / sig_pi ^ 2) +
     (etaf / (INR B * sqrt (INR M))) *
       ((isrc + gamma * rho * f_eta - f_etap) *
        dot M (p4_aux X) (phi s)) +
     etamu * dot M (fun j => p4_pi X j - p4_mu X j) (phi s)
     =
     (etaw / INR B) *
       ((k0 * rho * Delta * dot N (p4_w X) (phi s)) / sqrt (INR N)) +
     (etapi / INR B) *
       ((f_eta * rho * Delta * Ract * dot M (p4_pi X) (phi s) / sig_pi ^ 2) /
        sqrt (INR M)) +
     (etaf / INR B) *
       (((isrc + gamma * rho * f_eta - f_etap) *
         dot M (p4_aux X) (phi s)) / sqrt (INR M)) +
     etamu * dot M (fun j => p4_pi X j - p4_mu X j) (phi s)).
Proof.
  intros N M B gamma sig_pi etaw etapi etaf etamu k0 rho Delta Ract isrc f_eta f_etap
         phi w w_R X s s_next t1 t2 G HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsN : sqrt (INR N) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0; lra. }
    assert (HsM : sqrt (INR M) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0; lra. }
    assert (HBnz : INR B <> 0) by lra.
    assert (Hspi2 : sig_pi ^ 2 <> 0).
    { intro H; apply Hsig; nra. }
    assert (HBN : INR B * sqrt (INR N) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0 | H0];
      [apply HBnz; exact H0 | apply HsN; exact H0]. }
    assert (HBM : INR B * sqrt (INR M) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0 | H0];
      [apply HBnz; exact H0 | apply HsM; exact H0]. }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
