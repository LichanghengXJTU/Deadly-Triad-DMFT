From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0229_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat) (gamma : R)
         (phi psi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (P : Param4)
         (etaw etapi etaf etamu rho kc ka Delta Ract sigpi2 iCur fnext phis psis phisp theta_pi theta_mu : R),
  0 < INR N ->
  0 < INR M ->
  0 < INR Bbatch ->
  0 < sigpi2 ->
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  ((etaw / (INR Bbatch * sqrt (INR N))) *
       dot N (p4_w P) (fun j => (rho * kc * Delta * phis) * phi s j) =
     (etaw / (sqrt (INR Bbatch) * sqrt (INR N))) *
       dot N (p4_w P) (fun j => (rho * kc * Delta * phis) * phi s j) / sqrt (INR Bbatch)) /\
  ((etapi / (INR Bbatch * sqrt (INR M))) *
       dot M (p4_pi P) (fun j => (rho * ka * Delta * Ract * psis / sigpi2) * psi s j) =
     (etapi / (sqrt (INR Bbatch) * sqrt (INR M))) *
       dot M (p4_pi P) (fun j => (rho * ka * Delta * Ract * psis / sigpi2) * psi s j) / sqrt (INR Bbatch)) /\
  ((etaf / (INR Bbatch * sqrt (INR M))) *
       dot M (p4_aux P) (fun j => (iCur + gamma * rho * ka - fnext) * phisp * psi s_next j) =
     (etaf / (sqrt (INR Bbatch) * sqrt (INR M))) *
       dot M (p4_aux P) (fun j => (iCur + gamma * rho * ka - fnext) * phisp * psi s_next j) / sqrt (INR Bbatch)) /\
  (etamu * (theta_pi - theta_mu) * dot N (p4_mu P) (psi s) =
     dot N (p4_mu P) (fun j => etamu * (theta_pi - theta_mu) * psi s j)).
Proof.
  intros Y1 Y2 t1 t2 G N M Bbatch gamma phi psi w w_R s s_next P
         etaw etapi etaf etamu rho kc ka Delta Ract sigpi2 iCur fnext phis psis phisp theta_pi theta_mu
         HN HM HB HS.
  set (sb := sqrt (INR Bbatch)).
  assert (Hsb : sb * sb = INR Bbatch)
    by (unfold sb; apply sqrt_sqrt; lra).
  assert (Hsb_pos : 0 < sb)
    by (unfold sb; apply sqrt_lt_R0; lra).
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite <- Hsb.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - rewrite <- Hsb.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - rewrite <- Hsb.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - unfold dot.
    assert (Hrew :
      sumN N (fun j : nat => p4_mu P j * (etamu * (theta_pi - theta_mu) * psi s j)) =
      sumN N (fun j : nat => (etamu * (theta_pi - theta_mu)) * (p4_mu P j * psi s j))).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hrew.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
