From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0208_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (eta_w eta_pi B_batch sig_pi : R)
         (kc rho Delta R_act : R)
         (phis psis : Vec),
    0 < INR N ->
    0 < INR M ->
    0 < B_batch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (eta_w * kc * rho * Delta * dot M phis psis /
         (B_batch * sqrt (INR N)) +
       eta_pi * force_pi sig_pi rho Delta R_act /
         (B_batch * sqrt (INR M)) =
     ((sqrt B_batch * (eta_w / (B_batch * sqrt (INR N)))) / sqrt B_batch) *
       (kc * rho * Delta * dot M phis psis) +
     (eta_pi / (B_batch * sqrt (INR M))) *
       force_pi sig_pi rho Delta R_act).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         eta_w eta_pi B_batch sig_pi kc rho Delta R_act phis psis
         HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    assert (HNnz : sqrt (INR N) <> 0) by
      (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
    assert (HMnz : sqrt (INR M) <> 0) by
      (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
    assert (HBnz : B_batch <> 0) by
      (apply Rgt_not_eq; exact HB).
    assert (HsBnz : sqrt B_batch <> 0) by
      (apply Rgt_not_eq, sqrt_lt_R0; exact HB).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by
      (apply Rgt_not_eq; nra).
    assert (HBNnz : B_batch * sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [exact HB | apply sqrt_lt_R0; exact HN]).
    assert (HBMnz : B_batch * sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [exact HB | apply sqrt_lt_R0; exact HM]).
    field; repeat split;
      try lra;
      try exact HNnz;
      try exact HMnz;
      try exact HBnz;
      try exact HsBnz;
      try exact Hsig2;
      try exact HBNnz;
      try exact HBMnz;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           [lra | apply sqrt_lt_R0; lra]);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           [apply sqrt_lt_R0; lra | lra]).
Qed.
