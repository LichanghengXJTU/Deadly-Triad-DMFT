From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_Fw (N : nat) (phi : nat -> Vec) (w : Vec)
    (rho Delta f_eta : nat -> R) (s : nat -> nat) (b : nat) : R :=
  rho b * Delta b * f_eta b * proj_V N phi w (s b).

Definition Step02_Fpi (M : nat) (psi : nat -> Vec) (th_pi : Vec)
    (sig_pi : R) (rho Delta f_eta R_act : nat -> R)
    (s : nat -> nat) (b : nat) : R :=
  f_eta b * force_pi sig_pi (rho b) (Delta b) (R_act b)
    * proj_V M psi th_pi (s b).

Definition Step02_Feta (M : nat) (psi : nat -> Vec) (eta_vec : Vec)
    (iSp : nat -> R) (gamma : R) (rho f_eta fetaP : nat -> R)
    (s_prime : nat -> nat) (b : nat) : R :=
  (iSp b + gamma * rho b * f_eta b - fetaP b)
    * proj_V M psi eta_vec (s_prime b).

Theorem v0066_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
     dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
     = G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
          (s s_next : nat),
     0 < INR N ->
     proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
     = / sqrt (INR N)
       * (dot N (fun j => w_R j - w j) (phi s)
          + gamma * dot N w (phi s_next)))
  /\
  (forall (N M B : nat) (eta_w eta_pi eta_f gamma sig_pi : R)
          (p : Param4) (phi psi : nat -> Vec)
          (rho Delta f_eta R_act iSp fetaP : nat -> R)
          (s s_prime : nat -> nat),
     0 < INR N -> 0 < INR M -> 0 < INR B ->
     (eta_w / (INR B * sqrt (INR N)))
       * sumN B (Step02_Fw N phi (p4_w p) rho Delta f_eta s)
     + (eta_pi / (INR B * sqrt (INR M)))
       * sumN B (Step02_Fpi M psi (p4_pi p) sig_pi rho Delta f_eta R_act s)
     + (eta_f / (INR B * sqrt (INR M)))
       * sumN B (Step02_Feta M psi (p4_aux p) iSp gamma rho f_eta fetaP s_prime)
     =
     sumN B (fun b : nat =>
       (eta_w / (INR B * sqrt (INR N)))
         * Step02_Fw N phi (p4_w p) rho Delta f_eta s b
       + (eta_pi / (INR B * sqrt (INR M)))
         * Step02_Fpi M psi (p4_pi p) sig_pi rho Delta f_eta R_act s b
       + (eta_f / (INR B * sqrt (INR M)))
         * Step02_Feta M psi (p4_aux p) iSp gamma rho f_eta fetaP s_prime b)).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G.
    exact (eq06_dirac_embedding_elimination t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros N M B eta_w eta_pi eta_f gamma sig_pi p phi psi
           rho Delta f_eta R_act iSp fetaP s s_prime HN HM HB.
    rewrite <- (sumN_scale_l B
      (eta_w / (INR B * sqrt (INR N)))
      (Step02_Fw N phi (p4_w p) rho Delta f_eta s)).
    rewrite <- (sumN_scale_l B
      (eta_pi / (INR B * sqrt (INR M)))
      (Step02_Fpi M psi (p4_pi p) sig_pi rho Delta f_eta R_act s)).
    rewrite <- (sumN_scale_l B
      (eta_f / (INR B * sqrt (INR M)))
      (Step02_Feta M psi (p4_aux p) iSp gamma rho f_eta fetaP s_prime)).
    rewrite <- (sumN_plus B
      (fun b : nat =>
        (eta_w / (INR B * sqrt (INR N)))
          * Step02_Fw N phi (p4_w p) rho Delta f_eta s b)
      (fun b : nat =>
        (eta_pi / (INR B * sqrt (INR M)))
          * Step02_Fpi M psi (p4_pi p) sig_pi rho Delta f_eta R_act s b)).
    rewrite <- (sumN_plus B
      (fun b : nat =>
        (eta_w / (INR B * sqrt (INR N)))
          * Step02_Fw N phi (p4_w p) rho Delta f_eta s b
        + (eta_pi / (INR B * sqrt (INR M)))
          * Step02_Fpi M psi (p4_pi p) sig_pi rho Delta f_eta R_act s b)
      (fun b : nat =>
        (eta_f / (INR B * sqrt (INR M)))
          * Step02_Feta M psi (p4_aux p) iSp gamma rho f_eta fetaP s_prime b)).
    reflexivity.
Qed.
