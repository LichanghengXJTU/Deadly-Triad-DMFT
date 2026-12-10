From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0001_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N_td : nat) (gamma_td : R) (phi_td : nat -> Vec)
         (w_td wR_td : Vec) (s_td snext_td : nat)
         (B Nf Mf eta_w eta_pi rho deltaB deltaL phiF psiF Ract sigpi : R),
    0 < INR N_td ->
    0 < B ->
    0 < Nf ->
    0 < Mf ->
    0 < sigpi ->
    (dirac_eval t1
       (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1)) /\
    (proj_V N_td phi_td wR_td s_td
       + gamma_td * proj_V N_td phi_td w_td snext_td
       - proj_V N_td phi_td w_td s_td
     = ( / sqrt (INR N_td)) *
       (dot N_td (fun j => wR_td j - w_td j) (phi_td s_td)
        + gamma_td * dot N_td w_td (phi_td snext_td))) /\
    ((eta_w / (B * sqrt Nf)) * B * 1 * (rho * (deltaB + deltaL) * phiF)
     + (eta_pi / (B * sqrt Mf)) * B * 1 *
         (rho * (deltaB + deltaL) * Ract / (sigpi * sigpi) * psiF)
     =
     (sqrt B * (eta_w / (B * sqrt Nf))) * sqrt B *
         (rho * deltaB * phiF + rho * deltaL * phiF)
     + (sqrt B * (eta_pi / (B * sqrt Mf))) * sqrt B *
         (rho * deltaB * Ract / (sigpi * sigpi) * psiF
          + rho * deltaL * Ract / (sigpi * sigpi) * psiF)).
Proof.
  intros Y1 Y2 t1 t2 G N_td gamma_td phi_td w_td wR_td s_td snext_td
         B Nf Mf eta_w eta_pi rho deltaB deltaL phiF psiF Ract sigpi
         HNtd HB HNf HMf Hsig.
  split.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp
               N_td gamma_td phi_td w_td wR_td s_td snext_td HNtd).
    + remember (sqrt B) as sb eqn:Hsb_def.
      assert (Hsb_sq : sb * sb = B).
      { rewrite Hsb_def. apply sqrt_sqrt. lra. }
      assert (Hsb_pos : 0 < sb).
      { rewrite Hsb_def. apply sqrt_lt_R0. lra. }
      assert (Hsn_pos : 0 < sqrt Nf) by (apply sqrt_lt_R0; lra).
      assert (Hsm_pos : 0 < sqrt Mf) by (apply sqrt_lt_R0; lra).
      assert (Hden1 : sb * sb * sqrt Nf <> 0) by nra.
      assert (Hden2 : sb * sb * sqrt Mf <> 0) by nra.
      assert (Hden3 : sigpi * sigpi <> 0) by nra.
      rewrite <- Hsb_sq.
      field; repeat split; try assumption; nra.
Qed.
