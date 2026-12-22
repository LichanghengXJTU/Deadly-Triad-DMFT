From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0085_step02_dirac_embedding_and_td_decomp :
  forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat) (gamma eta_w eta_pi sig_pi : R)
         (phi psi : nat -> Vec) (w w_R theta_pi theta_mu : Vec)
         (s s_next : nat)
         (rho Delta fstar Ract : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    sig_pi <> 0 ->
    ( (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
      /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
          / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
      /\ ( (eta_w / (INR Bbatch * sqrt (INR N))) *
             sumN Bbatch (fun b => rho b * Delta b * dot N w (phi b))
           + (eta_pi / (INR Bbatch * sqrt (INR M))) *
             sumN Bbatch (fun b => fstar b * rho b * Delta b * Ract b / (sig_pi ^ 2) * dot M theta_pi (psi b))
           =
           (eta_w / sqrt (INR N)) *
             (sumN Bbatch (fun b => rho b * Delta b * dot N w (phi b)) / INR Bbatch)
           + (eta_pi / sqrt (INR M)) *
             (sumN Bbatch (fun b => fstar b * rho b * Delta b * Ract b / (sig_pi ^ 2) * dot M theta_pi (psi b)) / INR Bbatch))
      /\ (dot M theta_mu (fun _ : nat => 0) = 0)
    ).
Proof.
  intros Y1 Y2 t1 t2 G N M Bbatch gamma eta_w eta_pi sig_pi phi psi w w_R theta_pi theta_mu s s_next rho Delta fstar Ract HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - set (sw := sumN Bbatch (fun b : nat => rho b * Delta b * dot N w (phi b))).
    set (spi := sumN Bbatch (fun b : nat => fstar b * rho b * Delta b * Ract b / (sig_pi ^ 2) * dot M theta_pi (psi b))).
    assert (HBNZ : INR Bbatch <> 0).
    { apply Rgt_not_eq. exact HB. }
    assert (HsqrtN : sqrt (INR N) <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HN. }
    assert (HsqrtM : sqrt (INR M) <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HM. }
    assert (HprodN : INR Bbatch * sqrt (INR N) <> 0).
    { intros Hzero. destruct (Rmult_integral _ _ Hzero) as [H0 | H0].
      - apply HBNZ. exact H0.
      - apply HsqrtN. exact H0. }
    assert (HprodM : INR Bbatch * sqrt (INR M) <> 0).
    { intros Hzero. destruct (Rmult_integral _ _ Hzero) as [H0 | H0].
      - apply HBNZ. exact H0.
      - apply HsqrtM. exact H0. }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      intros Hzero. destruct (Rmult_integral _ _ Hzero) as [H0 | H0].
      - apply Hsig. exact H0.
      - apply Hsig. exact H0. }
    field; repeat split; try assumption; try lra; try nra.
  - unfold dot.
    assert (Hext : sumN M (fun j : nat => theta_mu j * 0) = sumN M (fun _ : nat => 0)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hext.
    apply sumN_zero.
Qed.
