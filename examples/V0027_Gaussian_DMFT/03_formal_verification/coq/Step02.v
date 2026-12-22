From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w : R) (Bbatch N : nat) : R :=
  eta_w / (INR Bbatch * sqrt (INR N)).

Definition step02_cpi (eta_pi : R) (Bbatch M : nat) : R :=
  eta_pi / (INR Bbatch * sqrt (INR M)).

Theorem v0027_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (eta_w eta_pi sig_pi gamma k_c ka : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (rho Delta fstar phib R_act psib : nat -> R)
         (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    dirac_eval s (fun y1 : nat =>
      dirac_eval (t2 y1) (fun y2 : nat => G y1 y2)) = G s (t2 s) /\
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j : nat => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next)) /\
    sumN Bbatch (fun b : nat =>
        ((step02_cw eta_w Bbatch N * k_c) *
           (rho b * Delta b * fstar b * phib b) +
         (step02_cpi eta_pi Bbatch M * ka) *
           (force_pi sig_pi (rho b) (Delta b) (R_act b) * psib b)) + 0)
    =
    (step02_cw eta_w Bbatch N * k_c) *
       sumN Bbatch (fun b : nat => rho b * Delta b * fstar b * phib b)
    + (step02_cpi eta_pi Bbatch M * ka) *
       sumN Bbatch (fun b : nat =>
          force_pi sig_pi (rho b) (Delta b) (R_act b) * psib b).
Proof.
  intros N M Bbatch eta_w eta_pi sig_pi gamma k_c ka
         phi w w_R s s_next rho Delta fstar phib R_act psib t2 G HN.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite sumN_plus.
    rewrite sumN_zero.
    rewrite Rplus_0_r.
    rewrite sumN_plus.
    rewrite sumN_scale_l.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
