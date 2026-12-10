From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0005_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (eta_w eta_pi gamma : R)
         (kc : nat -> R) (rho Delta phi_s Rfield psi_s : nat -> R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    dirac_eval t1 (fun y1 : Y1 => dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     Rinv (sqrt (INR N)) *
       (dot N (fun j : nat => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (sumN B
       (fun b : nat =>
          (eta_w / (INR B * sqrt (INR N))) * kc b * rho b * Delta b * phi_s b +
          (eta_pi / (INR B * sqrt (INR M))) * 1 * rho b * Delta b * Rfield b * psi_s b +
          0) =
     sumN B (fun b : nat =>
          (eta_w / (INR B * sqrt (INR N))) * kc b * rho b * Delta b * phi_s b) +
     sumN B (fun b : nat =>
          (eta_pi / (INR B * sqrt (INR M))) * 1 * rho b * Delta b * Rfield b * psi_s b)).
Proof.
  intros Y1 Y2 t1 t2 G N M B eta_w eta_pi gamma kc rho Delta phi_s Rfield psi_s phi w w_R s s_next hN.
  split.
  - apply eq06_dirac_embedding_elimination.
  - split.
    + apply eq03_v0001_td_residual_decomp.
      exact hN.
    + assert (Hzero :
        sumN B
          (fun b : nat =>
             (eta_w / (INR B * sqrt (INR N))) * kc b * rho b * Delta b * phi_s b +
             (eta_pi / (INR B * sqrt (INR M))) * 1 * rho b * Delta b * Rfield b * psi_s b +
             0) =
        sumN B
          (fun b : nat =>
             (eta_w / (INR B * sqrt (INR N))) * kc b * rho b * Delta b * phi_s b +
             (eta_pi / (INR B * sqrt (INR M))) * 1 * rho b * Delta b * Rfield b * psi_s b)).
      { apply sumN_ext.
        intros i Hi.
        ring.
      }
      rewrite Hzero.
      apply sumN_plus.
Qed.
