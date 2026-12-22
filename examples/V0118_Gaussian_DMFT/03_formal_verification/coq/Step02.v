From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (B N : nat) (eta_w : R) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition step02_cpi (B M : nat) (eta_pi : R) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition step02_Fw
  (N : nat) (phi : nat -> Vec) (w : Vec) (fstar rho Delta : R)
  (st : nat -> nat) (b : nat) : R :=
  fstar * rho * Delta * proj_V N phi w (st b).

Definition step02_Fpi
  (M : nat) (psi : nat -> Vec) (theta_pi : Vec)
  (sig_pi rho Delta : R) (R_act : nat -> R)
  (st : nat -> nat) (b : nat) : R :=
  force_pi sig_pi rho Delta (R_act b) * proj_V M psi theta_pi (st b).

Theorem v0118_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat) (P : Param3) (phi psi : nat -> Vec) (w_R : Vec)
         (gamma sig_pi eta_w eta_pi fstar rho Delta : R)
         (R_act : nat -> R) (st next_st : nat -> nat) (s0 s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    (
      dirac_eval s0
        (fun s1 : nat =>
           dirac_eval (next_st s1)
             (fun s2 : nat =>
                proj_V N phi (p_w P) s1 + gamma * proj_V N phi (p_w P) s2))
      =
      proj_V N phi (p_w P) s0 + gamma * proj_V N phi (p_w P) (next_st s0)
      /\
      proj_V N phi w_R s + gamma * proj_V N phi (p_w P) s_next - proj_V N phi (p_w P) s
      =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - (p_w P) j) (phi s)
         + gamma * dot N (p_w P) (phi s_next))
      /\
      step02_cw B N eta_w * sumN B (step02_Fw N phi (p_w P) fstar rho Delta st)
      =
      sumN B
        (fun b : nat =>
           (eta_w / INR B) *
             (step02_Fw N phi (p_w P) fstar rho Delta st b * / sqrt (INR N)))
      /\
      step02_cpi B M eta_pi * sumN B (step02_Fpi M psi (p_pi P) sig_pi rho Delta R_act st)
      =
      sumN B
        (fun b : nat =>
           (eta_pi / INR B) *
             (step02_Fpi M psi (p_pi P) sig_pi rho Delta R_act st b * / sqrt (INR M)))
      /\
      sumN B (fun b : nat => (0 : R) * proj_V M psi (p_mu P) (st b)) = 0
    ).
Proof.
  intros N M B P phi psi w_R gamma sig_pi eta_w eta_pi fstar rho Delta
         R_act st next_st s0 s s_next HN HM HB Hsig.
  assert (HsqrtN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
  assert (HsqrtM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat s0 next_st
             (fun y1 y2 : nat =>
                proj_V N phi (p_w P) y1 + gamma * proj_V N phi (p_w P) y2)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p_w P) w_R s s_next HN).
  - unfold step02_cw.
    rewrite sumN_scale_l, sumN_scale_r.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold step02_cpi.
    rewrite sumN_scale_l, sumN_scale_r.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - transitivity (sumN B (fun _ : nat => (0 : R))).
    + apply sumN_ext. intros b Hb'. ring.
    + apply sumN_zero.
Qed.
