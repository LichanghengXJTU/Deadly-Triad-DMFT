From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_phi4 (N : nat) (Jw Jpi Jmu Jeta : Vec) (S4 : Param4) : R :=
  dot N Jw (p4_w S4) + dot N Jpi (p4_pi S4) + dot N Jmu (p4_mu S4) + dot N Jeta (p4_aux S4).

Definition step02_cw (eta_w B_r sN : R) : R :=
  eta_w / (B_r * sN).

Definition step02_cpi (eta_pi B_r sM : R) : R :=
  eta_pi / (B_r * sM).

Definition step02_ceta (eta_f B_r sM : R) : R :=
  eta_f / (B_r * sM).

Definition step02_Dw (f_eta rho Delta phi_s : R) : R :=
  f_eta * rho * Delta * phi_s.

Definition step02_Dpi (ka rho Delta R_act psi_s sig_pi : R) : R :=
  ka * rho * Delta * R_act * psi_s / (sig_pi ^ 2).

Definition step02_Deta (i_s gamma rho f_eta f_eta_prime psi_s_prime : R) : R :=
  (i_s + gamma * rho * f_eta - f_eta_prime) * psi_s_prime.

Theorem v0212_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (Gfun : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma eta_w eta_pi eta_f sig_pi f_eta rho Delta phi_s ka R_act psi_s i_s f_eta_prime psi_s' B_r : R)
         (phi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (Jw Jpi Jmu Jeta : Vec) (S4 : Param4)
         (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < B_r),
  dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => Gfun y1 y2)) = Gfun t1 (t2 t1)
  /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
  /\ (step02_phi4 N Jw Jpi Jmu Jeta S4 =
      sumN N (fun j => Jw j * p4_w S4 j + Jpi j * p4_pi S4 j + Jmu j * p4_mu S4 j + Jeta j * p4_aux S4 j))
  /\ (step02_cw eta_w B_r (sqrt (INR N)) * step02_Dw f_eta rho Delta phi_s
      + step02_cpi eta_pi B_r (sqrt (INR M)) * step02_Dpi ka rho Delta R_act psi_s sig_pi
      + step02_ceta eta_f B_r (sqrt (INR M)) * step02_Deta i_s gamma rho f_eta f_eta_prime psi_s'
      =
      eta_w * step02_Dw f_eta rho Delta phi_s / (B_r * sqrt (INR N))
      + eta_pi * step02_Dpi ka rho Delta R_act psi_s sig_pi / (B_r * sqrt (INR M))
      + eta_f * step02_Deta i_s gamma rho f_eta f_eta_prime psi_s' / (B_r * sqrt (INR M))).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp. exact HN.
  - unfold step02_phi4, dot.
    symmetry.
    repeat rewrite sumN_plus.
    reflexivity.
  - unfold step02_cw, step02_cpi, step02_ceta.
    assert (HB_nz : B_r <> 0) by lra.
    assert (HsN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HsM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    assert (HsN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsN_pos).
    assert (HsM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsM_pos).
    assert (HprodN : B_r * sqrt (INR N) <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [HzB | HzS]; [exact (HB_nz HzB) | exact (HsN_nz HzS)]. }
    assert (HprodM : B_r * sqrt (INR M) <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [HzB | HzS]; [exact (HB_nz HzB) | exact (HsM_nz HzS)]. }
    field; repeat split; try assumption; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
