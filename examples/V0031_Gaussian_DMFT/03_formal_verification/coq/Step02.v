From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0031_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma eta_w eta_pi eta_f B_r : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (dpi qmu rho Delta Ract sig_pi etaDotPsi etaDotPsip ips kc : R),
    0 < INR N ->
    0 < INR M ->
    B_r <> 0 ->
    sig_pi <> 0 ->
    kc = dpi / qmu ->
    (dirac_eval s
       (fun y1 : nat =>
          dirac_eval s_next
            (fun y2 : nat => proj_V N phi w y1 + gamma * proj_V N phi w y2))
     = proj_V N phi w s + gamma * proj_V N phi w s_next)
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) +
           gamma * dot N w (phi s_next)))
    /\ ((eta_w / (B_r * sqrt (INR N))) * kc * rho *
          (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s)
        =
        (eta_w / (B_r * sqrt (INR N))) * (dpi / qmu) * rho *
          (/ sqrt (INR N) *
             (dot N (fun j => w_R j - w j) (phi s) +
              gamma * dot N w (phi s_next))))
    /\ ((eta_pi / (B_r * sqrt (INR M))) *
          (1 + etaDotPsi / sqrt (INR M)) *
          force_pi sig_pi rho Delta Ract
        =
        (eta_pi / (B_r * sqrt (INR M))) *
          force_pi sig_pi rho Delta Ract +
        (eta_pi / (B_r * sqrt (INR M))) *
          (etaDotPsi / sqrt (INR M)) *
          force_pi sig_pi rho Delta Ract)
    /\ ((eta_f / (B_r * sqrt (INR M))) *
          (ips + gamma * rho * (1 + etaDotPsi / sqrt (INR M)) -
           (1 + etaDotPsip / sqrt (INR M)))
        =
        (eta_f / (B_r * sqrt (INR M))) * ips +
        (eta_f / (B_r * sqrt (INR M))) * gamma * rho *
          (1 + etaDotPsi / sqrt (INR M)) -
        (eta_f / (B_r * sqrt (INR M))) *
          (1 + etaDotPsip / sqrt (INR M))).
Proof.
  intros N M gamma eta_w eta_pi eta_f B_r phi w w_R s s_next
         dpi qmu rho Delta Ract sig_pi etaDotPsi etaDotPsip ips kc
         HN HM HB Hsig Hkc.
  assert (HNs : sqrt (INR N) <> 0).
  { apply Rgt_not_eq, sqrt_lt_R0; exact HN. }
  assert (HMs : sqrt (INR M) <> 0).
  { apply Rgt_not_eq, sqrt_lt_R0; exact HM. }
  assert (HBM : B_r * sqrt (INR M) <> 0).
  { intro H0.
    destruct (Rmult_integral _ _ H0) as [H1 | H1].
    - exact (HB H1).
    - exact (HMs H1). }
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat s
             (fun _ : nat => s_next)
             (fun y1 y2 : nat => proj_V N phi w y1 + gamma * proj_V N phi w y2)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite Hkc.
    rewrite (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    reflexivity.
  - field; repeat split; try exact HBM; try exact HMs; try exact HB; try lra; try nra.
  - field; repeat split; try exact HBM; try exact HMs; try exact HB; try lra; try nra.
Qed.
