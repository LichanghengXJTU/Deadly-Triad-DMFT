From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0217_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma eta_w eta_pi B_r sig_pi rho Delta R_act fstar psi_p : R)
         (phi : nat -> Vec) (w w_R theta_pi theta_mu psi_vec : Vec)
         (s s_next : nat)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    dirac_eval t1 (fun x => dirac_eval (t2 x) (fun y => G x y)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                         gamma * dot N w (phi s_next))) /\
    ((eta_w / (B_r * sqrt (INR N))) * (rho * Delta * proj_V N phi w s) =
       eta_w * rho * Delta * proj_V N phi w s / (B_r * sqrt (INR N))) /\
    (fstar * force_pi sig_pi rho Delta R_act * psi_p =
       fstar * rho * Delta * R_act * psi_p / sig_pi ^ 2) /\
    ((eta_pi / (B_r * sqrt (INR M))) *
       (fstar * force_pi sig_pi rho Delta R_act * psi_p) =
       eta_pi * fstar * force_pi sig_pi rho Delta R_act * psi_p /
         (B_r * sqrt (INR M))) /\
    (dot M (fun j => (1 - eta_pi) * theta_pi j + eta_pi * theta_mu j) psi_vec =
       (1 - eta_pi) * dot M theta_pi psi_vec +
       eta_pi * dot M theta_mu psi_vec).
Proof.
  intros N M gamma eta_w eta_pi B_r sig_pi rho Delta R_act fstar psi_p
         phi w w_R theta_pi theta_mu psi_vec s s_next t1 t2 G HN HM HB Hs.
  assert (HBne : B_r <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HNne : sqrt (INR N) <> 0)
    by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
  assert (HMne : sqrt (INR M) <> 0)
    by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
  assert (Hsne : sig_pi <> 0) by (apply Rgt_not_eq; exact Hs).
  assert (Hs2pos : 0 < sig_pi ^ 2) by nra.
  assert (Hs2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hs2pos).
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HBNnz : B_r * sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
          [exact HB | apply sqrt_lt_R0; exact HN]).
    field; repeat split; try assumption; try lra; try nra.
  - unfold force_pi.
    field; repeat split; try assumption; try lra; try nra.
  - assert (HBMnz : B_r * sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
          [exact HB | apply sqrt_lt_R0; exact HM]).
    field; repeat split; try assumption; try lra; try nra.
  - unfold dot.
    transitivity (sumN M (fun j =>
      (1 - eta_pi) * (theta_pi j * psi_vec j) +
      eta_pi * (theta_mu j * psi_vec j))).
    + apply sumN_ext; intros j Hj; ring.
    + rewrite sumN_plus, !sumN_scale_l; reflexivity.
Qed.
