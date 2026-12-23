From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (B N : nat) (eta_w : R) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition Step02_cpi (B M : nat) (eta_pi : R) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition Step02_ceta (B M : nat) (eta_f : R) : R :=
  eta_f / (INR B * sqrt (INR M)).

Definition Step02_Fpi (ka sig_pi rho Delta R_act : R) : R :=
  ka * force_pi sig_pi rho Delta R_act.

Theorem v0214_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat)
         (gamma eta_w eta_pi eta_f sig_pi kc ka rho Delta R_act f_eta_s f_eta_sp instate : R)
         (phi psi : nat -> Vec) (w_R : Vec) (P : Param4)
         (Fw Fpi Feta : nat -> R) (s_b : nat -> nat) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
    /\ (proj_V N phi w_R s + gamma * proj_V N phi (p4_w P) s_next - proj_V N phi (p4_w P) s =
        / sqrt (INR N) * (dot N (fun j => w_R j - p4_w P j) (phi s) + gamma * dot N (p4_w P) (phi s_next)))
    /\ (Step02_Fpi ka sig_pi rho Delta R_act = ka * rho * Delta * R_act / (sig_pi ^ 2))
    /\ (INR B * sqrt (INR N) * Step02_cw B N eta_w = eta_w)
    /\ (INR B * sqrt (INR M) * Step02_cpi B M eta_pi = eta_pi)
    /\ (INR B * sqrt (INR M) * Step02_ceta B M eta_f = eta_f)
    /\ (sumN B (fun b => Step02_cw B N eta_w * (Fw b * proj_V N phi (p4_w P) (s_b b))
                         + Step02_cpi B M eta_pi * (Fpi b * proj_V M psi (p4_pi P) (s_b b))
                         + Step02_ceta B M eta_f * (Feta b * dot M (p4_aux P) (psi (s_b b)))) =
        Step02_cw B N eta_w * sumN B (fun b => Fw b * proj_V N phi (p4_w P) (s_b b))
        + Step02_cpi B M eta_pi * sumN B (fun b => Fpi b * proj_V M psi (p4_pi P) (s_b b))
        + Step02_ceta B M eta_f * sumN B (fun b => Feta b * dot M (p4_aux P) (psi (s_b b)))).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma eta_w eta_pi eta_f sig_pi kc ka rho Delta R_act f_eta_s f_eta_sp instate phi psi w_R P Fw Fpi Feta s_b s s_next HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w P) w_R s s_next HN).
  - unfold Step02_Fpi, force_pi.
    assert (Hsig_nz : sig_pi <> 0) by (apply Rgt_not_eq; lra).
    assert (Hsig2_nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
    field; repeat split; try lra; try nra; try assumption.
  - unfold Step02_cw.
    assert (HdenN : INR B * sqrt (INR N) <> 0).
    { apply Rgt_not_eq. apply Rmult_lt_0_compat. lra. apply sqrt_lt_R0. lra. }
    field; repeat split; try lra; try nra; try assumption; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold Step02_cpi.
    assert (HdenM : INR B * sqrt (INR M) <> 0).
    { apply Rgt_not_eq. apply Rmult_lt_0_compat. lra. apply sqrt_lt_R0. lra. }
    field; repeat split; try lra; try nra; try assumption; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold Step02_ceta.
    assert (HdenM2 : INR B * sqrt (INR M) <> 0).
    { apply Rgt_not_eq. apply Rmult_lt_0_compat. lra. apply sqrt_lt_R0. lra. }
    field; repeat split; try lra; try nra; try assumption; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    reflexivity.
Qed.
