From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0128_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1)
         (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M Bn : nat)
         (gamma : R)
         (phi : nat -> Vec)
         (w wR : Vec)
         (s s_next : nat)
         (sig_pi : R)
         (rho feta Delta iVal fetaP Ract phis psisp : nat -> R)
         (etaw etap etaf cw cpi ceta : R),
    (0 < INR N) ->
    (0 < INR M) ->
    (0 < Bn)%nat ->
    (0 < sig_pi) ->
    cw = etaw / (INR Bn * sqrt (INR N)) ->
    cpi = etap / (INR Bn * sqrt (INR M)) ->
    ceta = etaf / (INR Bn * sqrt (INR M)) ->
    (dirac_eval t1
       (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
     G t1 (t2 t1)) /\
    (proj_V N phi wR s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => wR j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (sumN Bn
       (fun b =>
          (etaw / (INR Bn * sqrt (INR N))) *
          (rho b * feta b * Delta b * phis b)) +
     sumN Bn
       (fun b =>
          (etap / (INR Bn * sqrt (INR M))) *
          force_pi sig_pi (rho b) (Delta b) (Ract b)) +
     sumN Bn
       (fun b =>
          (etaf / (INR Bn * sqrt (INR M))) *
          ((iVal b + gamma * rho b * feta b - fetaP b) * psisp b)) =
     cw * sumN Bn (fun b => rho b * feta b * Delta b * phis b) +
     cpi * sumN Bn
       (fun b => force_pi sig_pi (rho b) (Delta b) (Ract b)) +
     ceta * sumN Bn
       (fun b =>
          (iVal b + gamma * rho b * feta b - fetaP b) * psisp b)).
Proof.
  intros Y1 Y2 t1 t2 G N M Bn gamma phi w wR s s_next sig_pi
         rho feta Delta iVal fetaP Ract phis psisp
         etaw etap etaf cw cpi ceta
         HN HM HB Hsig Hcw Hcpi Hceta.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w wR s s_next HN).
  - rewrite Hcw, Hcpi, Hceta.
    rewrite <- (sumN_scale_l Bn
                  (etaw / (INR Bn * sqrt (INR N)))
                  (fun b => rho b * feta b * Delta b * phis b)).
    rewrite <- (sumN_scale_l Bn
                  (etap / (INR Bn * sqrt (INR M)))
                  (fun b => force_pi sig_pi (rho b) (Delta b) (Ract b))).
    rewrite <- (sumN_scale_l Bn
                  (etaf / (INR Bn * sqrt (INR M)))
                  (fun b =>
                     (iVal b + gamma * rho b * feta b - fetaP b) * psisp b)).
    reflexivity.
Qed.
