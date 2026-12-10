From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0027_step02_dirac_embedding_and_td_decomp :
  forall (N : nat)
         (gamma Bbatch Ndim Mdim etaw etapi sigpi qmu dpi rho Deltaw phis psis sigmu xi tau : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < Bbatch ->
    0 < Ndim ->
    0 < Mdim ->
    0 < sigpi ->
    0 < qmu ->
    and
      (forall (t1 : R) (t2 : R -> R) (G : R -> R -> R),
         dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
         G t1 (t2 t1))
      (and
         (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
            / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                              gamma * dot N w (phi s_next)))
         (sqrt Bbatch * (etaw / (Bbatch * sqrt Ndim)) +
            (etaw / (Bbatch * sqrt Ndim)) *
              (Bbatch * ((dpi / qmu) * rho * Deltaw * phis)) +
            (etapi / (Bbatch * sqrt Mdim)) *
              (Bbatch * (1 * rho * Deltaw * (sigmu * xi - tau) * psis / sigpi ^ 2)) =
          etaw / (sqrt Bbatch * sqrt Ndim) +
            etaw * dpi * rho * Deltaw * phis / (qmu * sqrt Ndim) +
            etapi * rho * Deltaw * (sigmu * xi - tau) * psis /
              (sigpi ^ 2 * sqrt Mdim))).
Proof.
  intros N gamma Bbatch Ndim Mdim etaw etapi sigpi qmu dpi rho Deltaw phis psis sigmu xi tau phi w w_R s s_next HN HB HNdim HMdim Hsigpi Hqmu.
  split.
  - intros t1 t2 G.
    exact (eq06_dirac_embedding_elimination t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + remember (sqrt Bbatch) as sb eqn:Esb.
      assert (HBsq : Bbatch = sb * sb).
      { subst sb. symmetry. apply sqrt_sqrt. lra. }
      assert (Hsb : 0 < sb).
      { subst sb. apply sqrt_lt_R0. lra. }
      assert (Hsn : 0 < sqrt Ndim).
      { apply sqrt_lt_R0. lra. }
      assert (Hsm : 0 < sqrt Mdim).
      { apply sqrt_lt_R0. lra. }
      rewrite HBsq.
      field; try assumption; try lra; try (apply Rgt_not_eq; nra).
Qed.
