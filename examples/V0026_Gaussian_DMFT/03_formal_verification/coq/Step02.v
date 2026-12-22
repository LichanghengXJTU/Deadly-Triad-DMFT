From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0026_step02_dirac_embedding_and_td_decomp :
  forall (N M Bnat : nat)
         (gamma eta_w eta_pi eta_f sig_pi sig_mu rho Delta R_act kc ka i_s f_s f_next : R)
         (phi psi : nat -> Vec) (s s_next : nat) (w w_R : Vec)
         (P : Param4),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bnat ->
    0 < sig_pi ->
    (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
       dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\
    (forall j : nat,
       (eta_w / (INR Bnat * sqrt (INR N))) *
           (kc * rho * Delta * phi s j)
       + (eta_pi / (INR Bnat * sqrt (INR M))) *
           (ka * force_pi sig_pi rho Delta R_act * psi s j)
       + 0 * (p4_mu P j)
       + (eta_f / (INR Bnat * sqrt (INR M))) *
           ((i_s + gamma * rho * f_s - f_next) * psi s_next j)
       =
       (eta_w * sqrt (INR M) * (kc * rho * Delta * phi s j)
        + sqrt (INR N) * eta_pi *
            (ka * force_pi sig_pi rho Delta R_act * psi s j)
        + sqrt (INR N) * eta_f *
            ((i_s + gamma * rho * f_s - f_next) * psi s_next j))
       / (INR Bnat * sqrt (INR N) * sqrt (INR M))).
Proof.
  intros N M Bnat gamma eta_w eta_pi eta_f sig_pi sig_mu rho Delta R_act
         kc ka i_s f_s f_next phi psi s s_next w w_R P HN HM HB Hs.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros j.
    assert (HBNz : INR Bnat <> 0) by (apply Rgt_not_eq; lra).
    assert (HNs : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HMs : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hspi : sig_pi <> 0) by (apply Rgt_not_eq; lra).
    assert (Hspi2 : sig_pi ^ 2 <> 0).
    { intro Hzero. nra. }
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
