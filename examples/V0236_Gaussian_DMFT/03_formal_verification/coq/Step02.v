From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0236_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (gamma : R)
         (phi psi : nat -> Vec)
         (p : Param4) (w_R : Vec) (s s_next : nat)
         (G : nat -> nat -> R) (tmap : nat -> nat)
         (sig_pi eta_w eta_pi eta_f B_r k_c k_a rho Delta R_act
          i_n f_s f_sp : R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    (dirac_eval s
       (fun y1 : nat => dirac_eval (tmap y1) (fun y2 : nat => G y1 y2))
       = G s (tmap s))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next
       - proj_V N phi (p4_w p) s
     = / sqrt (INR N) *
       (dot N (fun j : nat => w_R j - p4_w p j) (phi s)
        + gamma * dot N (p4_w p) (phi s_next)))
    /\
    (dot N
       (fun j : nat =>
          (eta_w / (B_r * sqrt (INR N))) * k_c * rho * Delta * phi s j)
       (phi s)
     = (eta_w * k_c * rho * Delta / (B_r * sqrt (INR N))) *
       dot N (phi s) (phi s))
    /\
    (dot M
       (fun j : nat =>
          (eta_pi / (B_r * sqrt (INR M))) * k_a *
          force_pi sig_pi rho Delta R_act * psi s j)
       (psi s)
     = (eta_pi * k_a * force_pi sig_pi rho Delta R_act /
        (B_r * sqrt (INR M))) *
       dot M (psi s) (psi s))
    /\
    (dot M
       (fun j : nat =>
          (eta_f / (B_r * sqrt (INR M))) *
          (i_n + gamma * rho * f_s - f_sp) * psi s_next j)
       (psi s_next)
     = (eta_f * (i_n + gamma * rho * f_s - f_sp) /
        (B_r * sqrt (INR M))) *
       dot M (psi s_next) (psi s_next))
    /\
    (dot M (fun j : nat => p4_mu p j - p4_pi p j) (psi s)
     = dot M (p4_mu p) (psi s) - dot M (p4_pi p) (psi s))
    /\
    ((1 + dot M (p4_aux p) (psi s) / sqrt (INR M))
       - (1 + dot M (p4_aux p) (psi s_next) / sqrt (INR M))
     = (dot M (p4_aux p) (psi s) - dot M (p4_aux p) (psi s_next))
       / sqrt (INR M)).
Proof.
  intros N M gamma phi psi p w_R s s_next G tmap
         sig_pi eta_w eta_pi eta_f B_r k_c k_a rho Delta R_act
         i_n f_s f_sp HN HM HBr Hsig.
  assert (HBnz : B_r <> 0) by lra.
  assert (HsNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HsMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HBNnz : B_r * sqrt (INR N) <> 0).
  { intro H0.
    apply Rmult_integral in H0.
    destruct H0 as [H0|H0].
    - exact (HBnz H0).
    - exact (HsNnz H0). }
  assert (HBMnz : B_r * sqrt (INR M) <> 0).
  { intro H0.
    apply Rmult_integral in H0.
    destruct H0 as [H0|H0].
    - exact (HBnz H0).
    - exact (HsMnz H0). }
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination nat nat s tmap G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_R s s_next HN).
  - unfold dot.
    rewrite <- (sumN_scale_l N ((eta_w * k_c * rho * Delta) / (B_r * sqrt (INR N))) (fun j : nat => phi s j * phi s j)).
    apply sumN_ext; intros j Hj.
    field; repeat split; assumption.
  - unfold dot.
    rewrite <- (sumN_scale_l M ((eta_pi * k_a * force_pi sig_pi rho Delta R_act) / (B_r * sqrt (INR M))) (fun j : nat => psi s j * psi s j)).
    apply sumN_ext; intros j Hj.
    field; repeat split; assumption.
  - unfold dot.
    rewrite <- (sumN_scale_l M ((eta_f * (i_n + gamma * rho * f_s - f_sp)) / (B_r * sqrt (INR M))) (fun j : nat => psi s_next j * psi s_next j)).
    apply sumN_ext; intros j Hj.
    field; repeat split; assumption.
  - unfold dot.
    rewrite <- (sumN_minus M (fun j : nat => p4_mu p j * psi s j) (fun j : nat => p4_pi p j * psi s j)).
    apply sumN_ext; intros j Hj.
    ring.
  - field; repeat split; assumption.
Qed.
