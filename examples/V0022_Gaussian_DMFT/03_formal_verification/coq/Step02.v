From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0022_step02_dirac_embedding_and_td_decomp :
  and
    (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
            (G : Y1 -> Y2 -> R),
       dirac_eval t1
         (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    (and
       (forall (N : nat) (gamma : R) (phi : nat -> Vec)
               (w w_R : Vec) (s s_next : nat),
          0 < INR N ->
          proj_V N phi w_R s + gamma * proj_V N phi w s_next -
            proj_V N phi w s =
          / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s) +
             gamma * dot N w (phi s_next)))
       (forall (N M : nat)
                  (etaw etapi Bbatch k0s rho rstep gamma wn phisp phis
                   tau sigmu xi psis sigpi : R),
             0 < INR N ->
             0 < INR M ->
             0 < Bbatch ->
             sigpi <> 0 ->
             etaw / (Bbatch * sqrt (INR N)) * k0s * rho *
               (rstep + gamma * wn * phisp / sqrt (INR N) -
                wn * phis / sqrt (INR N)) * phis
             + etapi / (Bbatch * sqrt (INR M)) * 1 * rho *
               (rstep + gamma * wn * phisp / sqrt (INR N) -
                wn * phis / sqrt (INR N)) * (tau + sigmu * xi) *
               psis / (sigpi ^ 2)
             =
             (sqrt Bbatch * (etaw / (Bbatch * sqrt (INR N))) /
               sqrt Bbatch) * k0s * rho *
               (rstep * phis + gamma * wn * phisp * phis / sqrt (INR N) -
                wn * phis ^ 2 / sqrt (INR N))
             + (etapi * 1 / (Bbatch * sqrt (INR M))) * rho *
               (rstep + gamma * wn * phisp / sqrt (INR N) -
                wn * phis / sqrt (INR N)) * (tau + sigmu * xi) *
               psis / (sigpi ^ 2))).
Proof.
  split.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + intros N gamma phi w w_R s s_next HN.
      exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + intros N M etaw etapi Bbatch k0s rho rstep gamma wn phisp phis
             tau sigmu xi psis sigpi HN HM HB Hsig.
      assert (HsN : sqrt (INR N) <> 0).
      { apply Rgt_not_eq. apply sqrt_lt_R0. lra. }
      assert (HsM : sqrt (INR M) <> 0).
      { apply Rgt_not_eq. apply sqrt_lt_R0. lra. }
      assert (HsB : sqrt Bbatch <> 0).
      { apply Rgt_not_eq. apply sqrt_lt_R0. lra. }
      assert (HBnz : Bbatch <> 0).
      { apply Rgt_not_eq. lra. }
      assert (HBN : Bbatch * sqrt (INR N) <> 0).
      { apply Rgt_not_eq. apply Rmult_lt_0_compat.
        - exact HB.
        - apply sqrt_lt_R0. lra. }
      assert (HBM : Bbatch * sqrt (INR M) <> 0).
      { apply Rgt_not_eq. apply Rmult_lt_0_compat.
        - exact HB.
        - apply sqrt_lt_R0. lra. }
      assert (HNB : sqrt (INR N) * Bbatch <> 0).
      { apply Rgt_not_eq. apply Rmult_lt_0_compat.
        - apply sqrt_lt_R0. lra.
        - exact HB. }
      assert (HMB : sqrt (INR M) * Bbatch <> 0).
      { apply Rgt_not_eq. apply Rmult_lt_0_compat.
        - apply sqrt_lt_R0. lra.
        - exact HB. }
      assert (Hsig2 : sigpi ^ 2 <> 0).
      { intro Hzero. apply Hsig. nra. }
      field; try assumption; try lra; try nra.
Qed.
