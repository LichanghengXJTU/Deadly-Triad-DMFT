From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0018_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N B M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (eta_w eta_pi c_w c_pi c_mu k_w k_pi F_w F_pi F_mu : R)
         (alpha beta deltaWeight rho rstep wn phis phisp : R),
    0 < INR N ->
    0 < INR B ->
    0 < INR M ->
    k_w = sqrt (INR B) * c_w ->
    k_pi = sqrt (INR B) * c_pi ->
    c_w = eta_w / (INR B * sqrt (INR N)) ->
    c_pi = eta_pi / (INR B * sqrt (INR M)) ->
    c_mu = 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    ((proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      Rinv (sqrt (INR N)) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next))) /\
     ((c_w * INR B * F_w = k_w * sqrt (INR B) * F_w) /\
      ((c_pi * INR B * F_pi = k_pi * sqrt (INR B) * F_pi) /\
       ((c_mu * INR B * F_mu = 0) /\
        (alpha * (c_w * INR B * F_w) +
           beta * (c_pi * INR B * F_pi) +
           deltaWeight *
             (rho *
                (rstep + gamma * wn * phisp / sqrt (INR N) -
                 wn * phis / sqrt (INR N)) * phis) =
         alpha * (k_w * sqrt (INR B) * F_w) +
           beta * (k_pi * sqrt (INR B) * F_pi) +
           deltaWeight *
             (rho * rstep * phis +
              gamma * rho * wn * phisp * phis / sqrt (INR N) -
              rho * wn * phis * phis / sqrt (INR N))))))).
Proof.
  intros Y1 Y2 t1 t2 G N B M gamma phi w w_R s s_next
         eta_w eta_pi c_w c_pi c_mu k_w k_pi F_w F_pi F_mu
         alpha beta deltaWeight rho rstep wn phis phisp
         HN HB HM Hkw Hkpi Hcw Hcpi Hcmu.
  assert (HsB : sqrt (INR B) * sqrt (INR B) = INR B).
  { apply sqrt_sqrt. lra. }
  assert (Hscale_w : c_w * INR B * F_w = k_w * sqrt (INR B) * F_w).
  { transitivity (c_w * (sqrt (INR B) * sqrt (INR B)) * F_w).
    - rewrite HsB. ring.
    - rewrite Hkw. ring. }
  assert (Hscale_pi : c_pi * INR B * F_pi = k_pi * sqrt (INR B) * F_pi).
  { transitivity (c_pi * (sqrt (INR B) * sqrt (INR B)) * F_pi).
    - rewrite HsB. ring.
    - rewrite Hkpi. ring. }
  assert (Hmain :
    alpha * (c_w * INR B * F_w) +
      beta * (c_pi * INR B * F_pi) +
      deltaWeight *
        (rho *
           (rstep + gamma * wn * phisp / sqrt (INR N) -
            wn * phis / sqrt (INR N)) * phis) =
    alpha * (k_w * sqrt (INR B) * F_w) +
      beta * (k_pi * sqrt (INR B) * F_pi) +
      deltaWeight *
        (rho * rstep * phis +
         gamma * rho * wn * phisp * phis / sqrt (INR N) -
         rho * wn * phis * phis / sqrt (INR N))).
  { rewrite Hscale_w, Hscale_pi.
    field; apply Rgt_not_eq, sqrt_lt_R0; lra. }
  split.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + split.
      * exact Hscale_w.
      * split.
        -- exact Hscale_pi.
        -- split.
           ++ rewrite Hcmu. ring.
           ++ exact Hmain.
Qed.
