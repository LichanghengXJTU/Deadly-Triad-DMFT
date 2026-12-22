From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0048_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (gamma : R) (phi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (G : nat -> nat -> R)
         (Bbatch eta_w eta_pi : R)
         (k0w rhoW DeltaW phiW : R)
         (k0p rhoP DeltaP Ract psiP sig_pi : R)
         (theta_mu_next theta_mu eta_mu F_mu : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval s (fun y1 : nat => dirac_eval s_next (fun y2 : nat => G y1 y2)) = G s s_next)
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\ ((sqrt Bbatch * (eta_w / (Bbatch * sqrt (INR N)))) *
           ((k0w * rhoW * DeltaW * phiW) / sqrt Bbatch) =
        (eta_w / (Bbatch * sqrt (INR N))) *
          (k0w * rhoW * DeltaW * phiW))
    /\ ((eta_pi / (Bbatch * sqrt (INR M))) *
           (k0p * force_pi sig_pi rhoP DeltaP Ract * psiP) =
        ((eta_pi / (Bbatch * sqrt (INR M))) / sig_pi ^ 2) *
          (k0p * rhoP * DeltaP * Ract * psiP))
    /\ (eta_mu = 0 ->
        theta_mu_next = theta_mu + (eta_mu / (Bbatch * sqrt (INR M))) * F_mu ->
        theta_mu_next = theta_mu).
Proof.
  intros N M gamma phi w w_R s s_next G Bbatch eta_w eta_pi
         k0w rhoW DeltaW phiW k0p rhoP DeltaP Ract psiP sig_pi
         theta_mu_next theta_mu eta_mu F_mu HN HM HB Hsig.
  assert (HNs : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HMs : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HBs : sqrt Bbatch <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HBN : Bbatch * sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  assert (HBM : Bbatch * sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro Htmp; nra).
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination s (fun (_ : nat) => s_next) G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  - unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  - intros Heta Hupd.
    rewrite Hupd, Heta.
    unfold Rdiv.
    ring.
Qed.
