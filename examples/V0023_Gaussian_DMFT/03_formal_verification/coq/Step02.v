From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0023_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (eta_w eta_pi k_c rho Delta phi_val : R)
         (sig_pi k_a R_act psi_val : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
      (dot N (fun j => w_R j - w j) (phi s) +
       gamma * dot N w (phi s_next))) /\
    (k_a * force_pi sig_pi rho Delta R_act * psi_val =
      k_a * rho * Delta * R_act / (sig_pi ^ 2) * psi_val) /\
    (sqrt (INR B) * (eta_w / (INR B * sqrt (INR N))) *
        sqrt (INR B) * (k_c * rho * Delta * phi_val) =
      eta_w * (k_c * rho * Delta * phi_val) / sqrt (INR N)) /\
    (sqrt (INR B) * (eta_pi / (INR B * sqrt (INR M))) *
        sqrt (INR B) *
        (k_a * force_pi sig_pi rho Delta R_act * psi_val) =
      eta_pi *
        (k_a * rho * Delta * R_act / (sig_pi ^ 2) * psi_val) /
        sqrt (INR M)).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma phi w w_R s s_next
         eta_w eta_pi k_c rho Delta phi_val sig_pi k_a R_act psi_val
         HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro H; apply Hsig; nra).
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra.
  - set (sB := sqrt (INR B)).
    set (sN := sqrt (INR N)).
    assert (HsB : sB * sB = INR B)
      by (unfold sB; apply sqrt_sqrt; lra).
    assert (HsBpos : 0 < sB)
      by (unfold sB; apply sqrt_lt_R0; lra).
    assert (HsNpos : 0 < sN)
      by (unfold sN; apply sqrt_lt_R0; lra).
    rewrite <- HsB.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra).
  - set (sB := sqrt (INR B)).
    set (sM := sqrt (INR M)).
    assert (HsB : sB * sB = INR B)
      by (unfold sB; apply sqrt_sqrt; lra).
    assert (HsBpos : 0 < sB)
      by (unfold sB; apply sqrt_lt_R0; lra).
    assert (HsMpos : 0 < sM)
      by (unfold sM; apply sqrt_lt_R0; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro H; apply Hsig; nra).
    rewrite <- HsB.
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra).
Qed.
