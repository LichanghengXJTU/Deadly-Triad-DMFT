From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0120_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (gamma eta_w eta_pi sig_pi q_mu rho Delta R_act d_pi : R)
         (Fw : nat -> R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    0 < q_mu ->
    0 < sig_pi ->
    (dirac_eval s
       (fun s1 =>
          dirac_eval w_R
            (fun w2 =>
               proj_V N phi w2 s1
               + gamma * proj_V N phi w s_next
               - proj_V N phi w s1))
     = proj_V N phi w_R s
       + gamma * proj_V N phi w s_next
       - proj_V N phi w s)
    /\ (proj_V N phi w_R s
          + gamma * proj_V N phi w s_next
          - proj_V N phi w s
        = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s)
           + gamma * dot N w (phi s_next)))
    /\ ((eta_w / (INR Bbatch * sqrt (INR N))) * sumN Bbatch Fw
        = (sqrt (INR Bbatch) * (eta_w / (INR Bbatch * sqrt (INR N))))
          * ((1 / sqrt (INR Bbatch)) * sumN Bbatch Fw))
    /\ ((eta_pi / (INR Bbatch * sqrt (INR M))) * (d_pi / q_mu)
          * rho * Delta * (R_act / sig_pi ^ 2)
        = (eta_pi / (INR Bbatch * sqrt (INR M))) * (d_pi / q_mu)
          * force_pi sig_pi rho Delta R_act).
Proof.
  intros N M Bbatch gamma eta_w eta_pi sig_pi q_mu rho Delta R_act d_pi Fw phi w w_R s s_next HN HM HB Hqmu Hsig.
  assert (HN_sqrt_nz : sqrt (INR N) <> 0)
    by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HM_sqrt_nz : sqrt (INR M) <> 0)
    by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HB_sqrt_nz : sqrt (INR Bbatch) <> 0)
    by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HB_nz : INR Bbatch <> 0)
    by (apply Rgt_not_eq; lra).
  assert (Hqmu_nz : q_mu <> 0)
    by (apply Rgt_not_eq; lra).
  assert (Hsig_nz : sig_pi <> 0)
    by (apply Rgt_not_eq; lra).
  assert (Hsig2_nz : sig_pi ^ 2 <> 0)
    by (apply Rgt_not_eq; nra).
  assert (HdenN_nz : INR Bbatch * sqrt (INR N) <> 0).
  { intro Hzero. apply Rmult_integral in Hzero.
    destruct Hzero as [H1 | H2]; [exact (HB_nz H1) | exact (HN_sqrt_nz H2)]. }
  assert (HdenM_nz : INR Bbatch * sqrt (INR M) <> 0).
  { intro Hzero. apply Rmult_integral in Hzero.
    destruct Hzero as [H1 | H2]; [exact (HB_nz H1) | exact (HM_sqrt_nz H2)]. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination
             s
             (fun _ : nat => w_R)
             (fun s1 w2 =>
                proj_V N phi w2 s1
                + gamma * proj_V N phi w s_next
                - proj_V N phi w s1)).
  - exact (eq03_v0001_td_residual_decomp
             N gamma phi w w_R s s_next HN).
  - field;
      repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold force_pi;
      field;
      repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
