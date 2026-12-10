From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0019_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (B : nat)
         (etaw etapi etamu Ndim Mdim kc ka rho Delta phi_s psi_s Rval sigma_pi_sq : R),
    0 < INR N ->
    0 < INR B ->
    0 < Ndim ->
    0 < Mdim ->
    0 < sigma_pi_sq ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j : nat => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    ((etaw / (INR B * sqrt Ndim)) * (kc * rho * Delta * phi_s) +
     (etapi / (INR B * sqrt Mdim)) *
       (ka * rho * Delta * (Rval / sigma_pi_sq) * psi_s) +
     (etamu / (INR B * sqrt Mdim)) * 0 =
     (etaw * kc * rho * Delta * phi_s) / (INR B * sqrt Ndim) +
     (etapi * ka * rho * Delta * Rval * psi_s) /
       (INR B * sqrt Mdim * sigma_pi_sq) + 0).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next B
         etaw etapi etamu Ndim Mdim kc ka rho Delta phi_s psi_s Rval sigma_pi_sq
         HN HB HNdim HMdim Hsig.
  split.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + assert (HsNpos : 0 < sqrt Ndim) by (apply sqrt_lt_R0; lra).
      assert (HsMpos : 0 < sqrt Mdim) by (apply sqrt_lt_R0; lra).
      assert (HD1pos : 0 < INR B * sqrt Ndim) by
        (apply Rmult_lt_0_compat; [exact HB | exact HsNpos]).
      assert (HD2pos : 0 < INR B * sqrt Mdim) by
        (apply Rmult_lt_0_compat; [exact HB | exact HsMpos]).
      assert (HD2Spos : 0 < (INR B * sqrt Mdim) * sigma_pi_sq) by
        (apply Rmult_lt_0_compat; [exact HD2pos | exact Hsig]).
      field; nra.
Qed.
