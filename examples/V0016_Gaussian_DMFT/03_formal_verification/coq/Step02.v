From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_Fw (N : nat) (k_c rho delta : R)
    (phi : nat -> Vec) (P : Param4) (s : nat) : R :=
  k_c * rho * delta * dot N (p4_w P) (phi s).

Definition Step02_Fpi (M : nat) (k_a rho delta R_act sig_pi : R)
    (psi : nat -> Vec) (P : Param4) (s : nat) : R :=
  k_a * rho * delta * R_act / (sig_pi ^ 2) * dot M (p4_pi P) (psi s).

Definition Step02_Fmu (M : nat) (psi : nat -> Vec) (P : Param4) (s : nat) : R :=
  dot M (p4_mu P) (psi s).

Definition Step02_Feta (M : nat) (gamma rho i_next : R)
    (psi : nat -> Vec) (P : Param4) (s s_next : nat) : R :=
  i_next + gamma * rho * (1 + dot M (p4_aux P) (psi s) / sqrt (INR M))
  - (1 + dot M (p4_aux P) (psi s_next) / sqrt (INR M)).

Theorem v0016_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma sig_pi rho delta R_act k_c k_a eta_w eta_pi eta_f i_next : R)
         (phi psi : nat -> Vec)
         (w w_R : Vec)
         (P : Param4)
         (s s_next : nat)
         (Gdirac : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    (dirac_eval s (fun y1 : nat =>
       dirac_eval s_next (fun y2 : nat => Gdirac y1 y2)) =
     Gdirac s s_next)
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)))
    /\
    (
      (((eta_w / INR B) / sqrt (INR N)) * INR B *
         Step02_Fw N k_c rho delta phi P s -
       eta_w * Step02_Fw N k_c rho delta phi P s / sqrt (INR N)) ^ 2
      +
      (((eta_pi / INR B) / sqrt (INR M)) * INR B *
         Step02_Fpi M k_a rho delta R_act sig_pi psi P s -
       eta_pi * Step02_Fpi M k_a rho delta R_act sig_pi psi P s / sqrt (INR M)) ^ 2
      +
      (((eta_f / INR B) / sqrt (INR M)) * INR B *
         Step02_Feta M gamma rho i_next psi P s s_next -
       eta_f * Step02_Feta M gamma rho i_next psi P s s_next / sqrt (INR M)) ^ 2
      +
      ((0 : R) * INR B * Step02_Fmu M psi P s) ^ 2 = 0
    ).
Proof.
  intros N M B gamma sig_pi rho delta R_act k_c k_a eta_w eta_pi eta_f i_next
         phi psi w w_R P s s_next Gdirac HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply (eq06_dirac_embedding_elimination (Y1:=nat) (Y2:=nat)
             s (fun _ : nat => s_next) Gdirac).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HB_nz : INR B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HN_sqrt_nz : sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HM_sqrt_nz : sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro H0; apply Hsig; nra).
    unfold Step02_Fw, Step02_Fpi, Step02_Fmu, Step02_Feta.
    field; repeat split; try assumption; try exact HB_nz;
      try exact HN_sqrt_nz; try exact HM_sqrt_nz; try exact Hsig2;
      try lra; try nra.
Qed.
