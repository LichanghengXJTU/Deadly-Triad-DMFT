From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0028_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma eta_w eta_pi fstar k0 rho Delta tau sigma_mu xi sig_pi phis psis : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    (dirac_eval s (fun y1 : nat =>
        dirac_eval s_next (fun y2 : nat => G y1 y2))
       = G s s_next)
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
          proj_V N phi w s =
        / sqrt (INR N) *
          (dot N (fun j : nat => w_R j - w j) (phi s) +
           gamma * dot N w (phi s_next)))
    /\ (INR B * (eta_w / (INR B * sqrt (INR N))) * fstar * rho * Delta * phis
        + INR B * (eta_pi / (INR B * sqrt (INR M))) * k0 * rho * Delta *
            ((tau + sigma_mu * xi) / (sig_pi ^ 2)) * psis
        =
        (sqrt (INR B) * (eta_w / (INR B * sqrt (INR N)))) *
          sqrt (INR B) * fstar * rho * Delta * phis
        + (sqrt (INR B) * (eta_pi / (INR B * sqrt (INR M)))) *
            sqrt (INR B) * k0 * rho * Delta *
            ((tau + sigma_mu * xi) / (sig_pi ^ 2)) * psis).
Proof.
  intros N M B gamma eta_w eta_pi fstar k0 rho Delta tau sigma_mu xi sig_pi phis psis phi w w_R s s_next G HN HM HB Hsig.
  split.
  - exact (eq06_dirac_embedding_elimination s (fun _ : nat => s_next) G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + remember (eta_w / (INR B * sqrt (INR N))) as cw eqn:Hcw.
      remember (eta_pi / (INR B * sqrt (INR M))) as cpi eqn:Hcpi.
      remember ((tau + sigma_mu * xi) / (sig_pi ^ 2)) as q eqn:Hq.
      set (sb := sqrt (INR B)).
      assert (HsqB : sb * sb = INR B).
      { unfold sb. apply sqrt_sqrt. lra. }
      rewrite <- HsqB.
      ring.
Qed.
