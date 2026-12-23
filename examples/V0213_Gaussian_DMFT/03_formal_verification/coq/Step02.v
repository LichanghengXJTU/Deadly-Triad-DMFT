From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0213_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (gamma eta_w eta_pi eta_f sig_pi rho Delta R_act k_c k_a i_n k_fp : R)
         (phi psi : nat -> Vec)
         (P : Param4)
         (w_R : Vec)
         (s s_next : nat)
         (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    sig_pi <> 0 ->
    dirac_eval s (fun y1 : nat => dirac_eval s_next (fun y2 : nat => G y1 y2)) = G s s_next /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w P) s_next - proj_V N phi (p4_w P) s =
      / sqrt (INR N) * (dot N (fun j => w_R j - p4_w P j) (phi s) +
                        gamma * dot N (p4_w P) (phi s_next))) /\
    ((eta_w / (INR Bbatch * sqrt (INR N))) *
       (INR Bbatch * (k_c * rho * Delta * dot N (p4_w P) (phi s))) =
     (eta_w / sqrt (INR N)) *
       (k_c * rho * Delta * dot N (p4_w P) (phi s))) /\
    ((eta_pi / (INR Bbatch * sqrt (INR M))) *
       (INR Bbatch * (k_a * force_pi sig_pi rho Delta R_act * dot M (p4_pi P) (psi s))) =
     (eta_pi / sqrt (INR M)) *
       (k_a * force_pi sig_pi rho Delta R_act * dot M (p4_pi P) (psi s))) /\
    ((eta_f / (INR Bbatch * sqrt (INR M))) *
       (INR Bbatch * ((i_n + gamma * rho * k_c - k_fp) * dot M (p4_aux P) (psi s_next))) =
     (eta_f / sqrt (INR M)) *
       ((i_n + gamma * rho * k_c - k_fp) * dot M (p4_aux P) (psi s_next))).
Proof.
  intros N M Bbatch gamma eta_w eta_pi eta_f sig_pi rho Delta R_act
         k_c k_a i_n k_fp phi psi P w_R s s_next G HN HM HB Hsig.
  assert (HB_nz : INR Bbatch <> 0) by lra.
  assert (HsN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HsM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HprodN : INR Bbatch * sqrt (INR N) <> 0).
  { intro H; apply Rmult_integral in H; destruct H as [H | H];
    [apply HB_nz; exact H | apply HsN_nz; exact H]. }
  assert (HprodM : INR Bbatch * sqrt (INR M) <> 0).
  { intro H; apply Rmult_integral in H; destruct H as [H | H];
    [apply HB_nz; exact H | apply HsM_nz; exact H]. }
  assert (Hsp2 : sig_pi ^ 2 <> 0) by (intro H; apply Hsig; nra).
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination (Y1 := nat) (Y2 := nat)
             s (fun _ : nat => s_next) G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w P) w_R s s_next HN).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold force_pi; field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
