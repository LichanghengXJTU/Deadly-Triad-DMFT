From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0013_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (gamma etaw etapi etaf sig_pi Bbatch : R)
         (phi psi : nat -> Vec)
         (w w_R theta_pi theta_mu eta : Vec)
         (s s_next : nat)
         (rho Delta R_act f rew fnext : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    sig_pi <> 0 ->
    ( dirac_eval s
        (fun y1 =>
           dirac_eval y1
             (fun y2 => dot N (fun j => w j * phi y1 j) (phi y2)))
      = dot N (fun j => w j * phi s j) (phi s) )
    /\
    ( proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) +
           gamma * dot N w (phi s_next)) )
    /\
    ( (etaw / (Bbatch * sqrt (INR N))) * (f * rho * Delta) * dot N w (phi s)
      + (etapi / (Bbatch * sqrt (INR M))) * force_pi sig_pi rho Delta R_act * dot M theta_pi (psi s)
      + (etaf / (Bbatch * sqrt (INR M))) * (rew + gamma * rho * f - fnext) * dot M eta (psi s)
      + 0 * dot M theta_mu (psi s)
      =
      (sqrt Bbatch * (etaw / (Bbatch * sqrt (INR N)))) *
        ((f * rho * Delta) / sqrt Bbatch) * dot N w (phi s)
      + (etapi / (Bbatch * sqrt (INR M))) * force_pi sig_pi rho Delta R_act * dot M theta_pi (psi s)
      + (etaf / (Bbatch * sqrt (INR M))) * (rew + gamma * rho * f - fnext) * dot M eta (psi s)
      + 0 * dot M theta_mu (psi s) ).
Proof.
  intros N M gamma etaw etapi etaf sig_pi Bbatch
         phi psi w w_R theta_pi theta_mu eta
         s s_next rho Delta R_act f rew fnext
         HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination nat nat s
             (fun y => y)
             (fun y1 y2 => dot N (fun j => w j * phi y1 j) (phi y2))).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro Hzero; apply Hsig; nra).
    assert (HsN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
    assert (HsM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HsB_pos : 0 < sqrt Bbatch) by (apply sqrt_lt_R0; exact HB).
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
