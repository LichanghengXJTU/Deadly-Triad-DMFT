From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_f_eta (M : nat) (P : Param4) (psi : nat -> Vec) (s : nat) : R :=
  1 + dot M (p4_aux P) (psi s) / sqrt (INR M).

Theorem v0170_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (P : Param4) (phi psi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (gamma eta_w eta_pi eta_f B sum_fw : R)
         (sig_pi rho Delta R_act k0 psi_s psi_p i_s : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (sqrt B * (eta_w / (B * sqrt (INR N))) =
     eta_w / (sqrt B * sqrt (INR N))) /\
    ((sqrt B * (eta_w / (B * sqrt (INR N)))) * (sum_fw / sqrt B) =
     (eta_w / (B * sqrt (INR N))) * sum_fw) /\
    ((eta_pi / (B * sqrt (INR M))) *
       (k0 * force_pi sig_pi rho Delta R_act * psi_s) =
     eta_pi * k0 * rho * Delta * R_act * psi_s /
       (B * sqrt (INR M) * sig_pi ^ 2)) /\
    ((eta_f / (B * sqrt (INR M))) *
       (i_s + gamma * rho * step02_f_eta M P psi s -
        step02_f_eta M P psi s_next) * psi_p =
     eta_f * psi_p *
       (i_s + gamma * rho * step02_f_eta M P psi s -
        step02_f_eta M P psi s_next) / (B * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M P phi psi w w_R s s_next
         gamma eta_w eta_pi eta_f B sum_fw sig_pi rho Delta R_act
         k0 psi_s psi_p i_s HN HM HB Hsig.
  assert (HNnz : sqrt (INR N) <> 0) by
    (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HMnz : sqrt (INR M) <> 0) by
    (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HBnz : B <> 0) by (apply Rgt_not_eq; lra).
  assert (HsBnz : sqrt B <> 0) by
    (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (Hsig_nz : sig_pi <> 0) by (apply Rgt_not_eq; lra).
  assert (Hsig2_nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (sb := sqrt B).
    assert (Hsb : sb * sb = B) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_nz : sb <> 0) by
      (unfold sb; apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    rewrite <- Hsb.
    field; repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (intro H; repeat match goal with
           | H0 : _ * _ = 0 |- _ =>
               apply Rmult_integral in H0; destruct H0 as [H0 | H0]
           end; contradiction).
  - field; repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (intro H; repeat match goal with
           | H0 : _ * _ = 0 |- _ =>
               apply Rmult_integral in H0; destruct H0 as [H0 | H0]
           end; contradiction).
  - unfold force_pi.
    field; repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (intro H; repeat match goal with
           | H0 : _ * _ = 0 |- _ =>
               apply Rmult_integral in H0; destruct H0 as [H0 | H0]
           end; contradiction).
  - field; repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (intro H; repeat match goal with
           | H0 : _ * _ = 0 |- _ =>
               apply Rmult_integral in H0; destruct H0 as [H0 | H0]
           end; contradiction).
Qed.
