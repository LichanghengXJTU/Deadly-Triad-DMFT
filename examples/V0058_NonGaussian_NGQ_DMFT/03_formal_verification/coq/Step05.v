From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0058_ngq_step05_trace_Q_parameters :
  forall (B : nat) (Ndim Mdim sig_pi eta_w eta_pi : R)
         (kc ka rho Delta Rfac : nat -> R)
         (HN : 0 < Ndim) (HM : 0 < Mdim)
         (Hsig : sig_pi <> 0) (HB : 0 < INR B),
  ( (1 / INR B) *
      sumN B (fun b => (eta_w / sqrt Ndim * kc b * rho b * Delta b) ^ 2)
    = eta_w ^ 2 / (INR B * Ndim) *
      sumN B (fun b => (kc b) ^ 2 * (rho b * Delta b) ^ 2) )
  /\
  ( (1 / INR B) *
      sumN B (fun b => (eta_pi / (sqrt Mdim * sig_pi ^ 2) * ka b * rho b * Delta b * Rfac b) ^ 2)
    = eta_pi ^ 2 / (INR B * Mdim * sig_pi ^ 4) *
      sumN B (fun b => (ka b) ^ 2 * (rho b * Delta b * Rfac b) ^ 2) )
  /\
  ( (1 / INR B) *
      sumN B (fun b =>
        (eta_w / sqrt Ndim * kc b * rho b * Delta b) *
        (eta_pi / (sqrt Mdim * sig_pi ^ 2) * ka b * rho b * Delta b * Rfac b))
    = eta_w * eta_pi / (INR B * sqrt Ndim * sqrt Mdim * sig_pi ^ 2) *
      sumN B (fun b => kc b * ka b * (rho b * Delta b) ^ 2 * Rfac b) ).
Proof.
  intros B Ndim Mdim sig_pi eta_w eta_pi kc ka rho Delta Rfac HN HM Hsig HB.
  set (sN := sqrt Ndim) in *.
  set (sM := sqrt Mdim) in *.
  assert (HsN_eq : sN * sN = Ndim)
    by (unfold sN; apply sqrt_sqrt; lra).
  assert (HsM_eq : sM * sM = Mdim)
    by (unfold sM; apply sqrt_sqrt; lra).
  assert (HsN_nz : sN <> 0)
    by (unfold sN; apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HsM_nz : sM <> 0)
    by (unfold sM; apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HB_nz : INR B <> 0) by lra.
  assert (HN_nz : Ndim <> 0) by lra.
  assert (HM_nz : Mdim <> 0) by lra.
  assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro H; apply Hsig; nra).
  assert (Hsig4 : sig_pi ^ 4 <> 0) by (intro H; apply Hsig; nra).
  repeat match goal with |- _ /\ _ => split end.
  - assert (Hsum :
        sumN B (fun b => (eta_w / sN * kc b * rho b * Delta b) ^ 2)
        = (eta_w ^ 2 / Ndim) *
          sumN B (fun b => (kc b) ^ 2 * (rho b * Delta b) ^ 2)).
    { rewrite <- (sumN_scale_l B (eta_w ^ 2 / Ndim)
                   (fun b => (kc b) ^ 2 * (rho b * Delta b) ^ 2)).
      apply sumN_ext. intros b Hb.
      rewrite <- HsN_eq.
      field; repeat split; try lra; try nra;
        try exact HB_nz; try exact HN_nz; try exact HM_nz;
        try exact HsN_nz; try exact HsM_nz; try exact Hsig2; try exact Hsig4;
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra). }
    rewrite Hsum.
    field; repeat split; try lra; try nra;
      try exact HB_nz; try exact HN_nz; try exact HM_nz;
      try exact HsN_nz; try exact HsM_nz; try exact Hsig2; try exact Hsig4;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - assert (Hsum :
        sumN B (fun b => (eta_pi / (sM * sig_pi ^ 2) * ka b * rho b * Delta b * Rfac b) ^ 2)
        = (eta_pi ^ 2 / (Mdim * sig_pi ^ 4)) *
          sumN B (fun b => (ka b) ^ 2 * (rho b * Delta b * Rfac b) ^ 2)).
    { rewrite <- (sumN_scale_l B (eta_pi ^ 2 / (Mdim * sig_pi ^ 4))
                   (fun b => (ka b) ^ 2 * (rho b * Delta b * Rfac b) ^ 2)).
      apply sumN_ext. intros b Hb.
      rewrite <- HsM_eq.
      field; repeat split; try lra; try nra;
        try exact HB_nz; try exact HN_nz; try exact HM_nz;
        try exact HsN_nz; try exact HsM_nz; try exact Hsig2; try exact Hsig4;
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra). }
    rewrite Hsum.
    field; repeat split; try lra; try nra;
      try exact HB_nz; try exact HN_nz; try exact HM_nz;
      try exact HsN_nz; try exact HsM_nz; try exact Hsig2; try exact Hsig4;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - assert (Hsum :
        sumN B (fun b =>
          (eta_w / sN * kc b * rho b * Delta b) *
          (eta_pi / (sM * sig_pi ^ 2) * ka b * rho b * Delta b * Rfac b))
        = (eta_w * eta_pi / (sN * sM * sig_pi ^ 2)) *
          sumN B (fun b => kc b * ka b * (rho b * Delta b) ^ 2 * Rfac b)).
    { rewrite <- (sumN_scale_l B (eta_w * eta_pi / (sN * sM * sig_pi ^ 2))
                   (fun b => kc b * ka b * (rho b * Delta b) ^ 2 * Rfac b)).
      apply sumN_ext. intros b Hb.
      field; repeat split; try lra; try nra;
        try exact HB_nz; try exact HN_nz; try exact HM_nz;
        try exact HsN_nz; try exact HsM_nz; try exact Hsig2; try exact Hsig4;
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra). }
    rewrite Hsum.
    field; repeat split; try lra; try nra;
      try exact HB_nz; try exact HN_nz; try exact HM_nz;
      try exact HsN_nz; try exact HsM_nz; try exact Hsig2; try exact Hsig4;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
