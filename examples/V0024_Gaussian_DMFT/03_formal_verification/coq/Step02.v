From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0024_step02_dirac_embedding_and_td_decomp :
  forall {Y1 Y2 : Type}
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat)
         (gamma etaw etapi etamu rho Delta phis psis
          sigpi sigmu tau xi kc ka : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sigpi ->
    0 < sigmu ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (sqrt (INR B) * (etaw / (INR B * sqrt (INR N))) *
       ((kc * rho * Delta * phis) / sqrt (INR B)) +
     (etapi / (INR B * sqrt (INR M))) *
       (ka * rho * Delta * (tau + sigmu * xi) * psis / (sigpi ^ 2)) +
     (etamu / (INR B * sqrt (INR M))) * 0 =
     (etaw * (kc * rho * Delta * phis)) /
       (INR B * sqrt (INR N)) +
     (etapi * ka * rho * Delta * (tau + sigmu * xi) * psis) /
       (INR B * sqrt (INR M) * sigpi ^ 2)).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma etaw etapi etamu rho Delta phis psis
         sigpi sigmu tau xi kc ka phi w w_R s s_next
         HN HM HB Hsigpi Hsigmu.
  split.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + assert (HsN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
      assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
      assert (HsB : 0 < sqrt (INR B)) by (apply sqrt_lt_R0; lra).
      assert (Hspi2 : 0 < sigpi ^ 2) by nra.
      field; try (apply Rgt_not_eq; nra); try nra; try lra.
Qed.
