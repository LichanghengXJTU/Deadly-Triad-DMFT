From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_f_eta (M : nat) (p : Param4) (psi : nat -> Vec) (s : nat) : R :=
  1 + dot M (p4_aux p) (psi s) / sqrt (INR M).

Theorem v0202_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (HN : 0 < INR N) (HM : 0 < INR M)
         (gamma : R) (phi psi : nat -> Vec)
         (w_R : Vec) (p : Param4) (s s_next : nat)
         (eta_w eta_pi eta_f B_r rho Delta R_act sig_pi
          phis psis psi_sp istate f_eta_np : R),
    0 < B_r ->
    0 < sig_pi ->
    dirac_eval p
      (fun q : Param4 =>
         dirac_eval (p4_aux q) (fun eta_v : Vec => dot M eta_v (psi s)))
      = dot M (p4_aux p) (psi s)
    /\
    (proj_V N phi w_R s
       + gamma * proj_V N phi (p4_w p) s_next
       - proj_V N phi (p4_w p) s
     = / sqrt (INR N) *
       (dot N (fun j => w_R j - (p4_w p) j) (phi s)
        + gamma * dot N (p4_w p) (phi s_next)))
    /\
    (rho * Delta *
       ((eta_w / (B_r * sqrt (INR N))) * 1 * phis
        + (eta_pi / (B_r * sqrt (INR M))) *
          step02_f_eta M p psi s * R_act * psis / sig_pi ^ 2)
     + (eta_f / (B_r * sqrt (INR M))) *
       (istate + gamma * rho * step02_f_eta M p psi s - f_eta_np) * psi_sp
     =
     (eta_w / (B_r * sqrt (INR N))) * rho * Delta * phis
     + (eta_pi / (B_r * sqrt (INR M))) * rho * Delta *
       step02_f_eta M p psi s * R_act * psis / sig_pi ^ 2
     + (eta_f / (B_r * sqrt (INR M))) *
       (istate + gamma * rho * step02_f_eta M p psi s - f_eta_np) * psi_sp).
Proof.
  intros N M HN HM gamma phi psi w_R p s s_next
         eta_w eta_pi eta_f B_r rho Delta R_act sig_pi
         phis psis psi_sp istate f_eta_np HBr Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - unfold dirac_eval; reflexivity.
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_R s s_next HN).
  - remember (step02_f_eta M p psi s) as fes.
    assert (HBnz : B_r <> 0) by lra.
    assert (HNnz : sqrt (INR N) <> 0).
    { apply Rgt_not_eq; apply sqrt_lt_R0; exact HN. }
    assert (HMnz : sqrt (INR M) <> 0).
    { apply Rgt_not_eq; apply sqrt_lt_R0; exact HM. }
    assert (HBNnz : B_r * sqrt (INR N) <> 0).
    { intro Hprod0.
      destruct (Rmult_integral _ _ Hprod0) as [HB0 | HN0].
      - exact (HBnz HB0).
      - exact (HNnz HN0). }
    assert (HBMnz : B_r * sqrt (INR M) <> 0).
    { intro Hprod0.
      destruct (Rmult_integral _ _ Hprod0) as [HB0 | HM0].
      - exact (HBnz HB0).
      - exact (HMnz HM0). }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { apply Rgt_not_eq; nra. }
    field; repeat match goal with |- _ /\ _ => split end;
      try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
