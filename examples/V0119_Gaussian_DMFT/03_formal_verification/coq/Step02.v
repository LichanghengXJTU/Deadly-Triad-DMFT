From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0119_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (gamma etaw etapii sig_pi kc ka rho Delta R_act : R)
         (phi psi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (p : Param3),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    0 < sig_pi ->
    ( dirac_eval (p_w p)
        (fun w0 : Vec =>
           dirac_eval (p_pi p)
             (fun pi0 : Vec =>
                dot N w0 (phi s) + dot N pi0 (psi s) + dot N (p_mu p) (psi s)))
      = dot N (p_w p) (phi s) + dot N (p_pi p) (psi s) + dot N (p_mu p) (psi s) )
    /\
    ( proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) )
    /\
    ( (etaw / (INR Bbatch * sqrt (INR N))) *
        dot N (fun j => kc * rho * Delta * phi s j) (p_w p)
      = (etaw * kc * rho * Delta / (INR Bbatch * sqrt (INR N))) *
        dot N (phi s) (p_w p) )
    /\
    ( (etapii / (INR Bbatch * sqrt (INR M))) *
        (ka * force_pi sig_pi rho Delta R_act * dot M (psi s) (p_pi p))
      = (etapii * ka * force_pi sig_pi rho Delta R_act /
          (INR Bbatch * sqrt (INR M))) *
        dot M (psi s) (p_pi p) ).
Proof.
  intros N M Bbatch gamma etaw etapii sig_pi kc ka rho Delta R_act
         phi psi w w_R s s_next p HN HM HB Hsig.
  assert (Hsig2 : sig_pi ^ 2 <> 0).
  { apply Rgt_not_eq. nra. }
  assert (Hden_w : INR Bbatch * sqrt (INR N) <> 0).
  { apply Rgt_not_eq. apply Rmult_lt_0_compat.
    exact HB.
    apply sqrt_lt_R0. lra. }
  assert (Hden_m : INR Bbatch * sqrt (INR M) <> 0).
  { apply Rgt_not_eq. apply Rmult_lt_0_compat.
    exact HB.
    apply sqrt_lt_R0. lra. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Vec Vec (p_w p)
             (fun _ : Vec => p_pi p)
             (fun (w0 pi0 : Vec) =>
                dot N w0 (phi s) + dot N pi0 (psi s) + dot N (p_mu p) (psi s))).
  - apply eq03_v0001_td_residual_decomp. exact HN.
  - assert (Hscale_w :
            dot N (fun j => kc * rho * Delta * phi s j) (p_w p)
            = (kc * rho * Delta) * dot N (phi s) (p_w p)).
    { unfold dot. rewrite <- sumN_scale_l.
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hscale_w.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
