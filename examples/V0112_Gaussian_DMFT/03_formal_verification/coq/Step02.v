From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_Sw (B s : nat) (rho Delta : nat -> R) (phi : nat -> Vec) : R :=
  (sumN B (fun b => rho b * Delta b * (phi (s + b)%nat 0%nat))) / INR B.

Definition Step02_Spi (M B s : nat) (sig_pi : R)
    (f_eta rho Delta R_act : nat -> R)
    (p : Param4) (psi : nat -> Vec) : R :=
  (sumN B (fun b =>
      f_eta b * rho b * Delta b * (R_act b / (sig_pi ^ 2)) *
      dot M (p4_pi p) (psi (s + b)%nat))) / INR B.

Definition Step02_Seta (M B s : nat) (gamma : R)
    (i f_eta f_next : nat -> R)
    (p : Param4) (psi : nat -> Vec) : R :=
  (sumN B (fun b =>
      (i b + gamma * f_eta b - f_next b) *
      dot M (p4_aux p) (psi (s + b)%nat))) / INR B.

Theorem v0112_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat) (gamma eta_w eta_pi eta_f sig_pi : R)
         (phi psi : nat -> Vec) (w_R : Vec) (p : Param4)
         (rho Delta R_act f_eta f_next i : nat -> R)
         (s s_next : nat) (Delta0 : R),
    0 < INR N ->
    0 < INR B ->
    (dirac_eval s (fun _ : nat => dirac_eval s_next (fun _ : nat => Delta0)) = Delta0)
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next
       - proj_V N phi (p4_w p) s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - p4_w p j) (phi s)
        + gamma * dot N (p4_w p) (phi s_next)))
    /\
    ((eta_w / (INR B * sqrt (INR N))) *
       (INR B * Step02_Sw B s rho Delta phi) =
     (sqrt (INR B) * (eta_w / (INR B * sqrt (INR N)))) *
       (sqrt (INR B) * Step02_Sw B s rho Delta phi))
    /\
    ((eta_pi / (INR B * sqrt (INR M))) *
       (INR B * Step02_Spi M B s sig_pi f_eta rho Delta R_act p psi) =
     (sqrt (INR B) * (eta_pi / (INR B * sqrt (INR M)))) *
       (sqrt (INR B) * Step02_Spi M B s sig_pi f_eta rho Delta R_act p psi))
    /\
    ((eta_f / (INR B * sqrt (INR M))) *
       (INR B * Step02_Seta M B s gamma i f_eta f_next p psi) =
     (sqrt (INR B) * (eta_f / (INR B * sqrt (INR M)))) *
       (sqrt (INR B) * Step02_Seta M B s gamma i f_eta f_next p psi)).
Proof.
  intros N M B gamma eta_w eta_pi eta_f sig_pi phi psi w_R p
         rho Delta R_act f_eta f_next i s s_next Delta0 HN HB.
  remember (sqrt (INR B)) as sb eqn:HsBdef.
  assert (Hsq : sb * sb = INR B) by (rewrite HsBdef; apply sqrt_sqrt; lra).
  assert (Hscale : forall c S, c * (INR B * S) =
    (sb * c) * (sb * S)).
  { intros c S. rewrite <- Hsq at 1. ring. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat s
             (fun _ : nat => s_next)
             (fun (_ : nat) (_ : nat) => Delta0)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_R s s_next HN).
  - apply Hscale.
  - apply Hscale.
  - apply Hscale.
Qed.
