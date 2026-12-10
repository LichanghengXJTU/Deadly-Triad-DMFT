From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0004_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (iA rho eta_n psi_s psi_p Delta Rres sigma_pi : R),
    0 < INR N ->
    sqrt (INR M) <> 0 ->
    sigma_pi <> 0 ->
    sigma_pi ^ 2 <> 0 ->
    (dirac_eval t1 (fun y1 : Y1 => dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) = G t1 (t2 t1)) /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s = / sqrt (INR N) * (dot N (fun j : nat => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\ (iA + gamma * rho * (1 + eta_n * psi_s / sqrt (INR M)) - (1 + eta_n * psi_p / sqrt (INR M)) = iA - 1 + gamma * rho + (gamma * rho * eta_n * psi_s - eta_n * psi_p) / sqrt (INR M)) /\ ((1 + eta_n * psi_s / sqrt (INR M)) * rho * Delta * Rres * psi_p / (sigma_pi ^ 2) = rho * Delta * Rres * psi_p / (sigma_pi ^ 2) + (eta_n * psi_s / sqrt (INR M)) * rho * Delta * Rres * psi_p / (sigma_pi ^ 2)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         iA rho eta_n psi_s psi_p Delta Rres sigma_pi HN HM Hsig Hsig2.
  split.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + split.
      * unfold Rdiv. ring.
      * unfold Rdiv. ring.
Qed.
