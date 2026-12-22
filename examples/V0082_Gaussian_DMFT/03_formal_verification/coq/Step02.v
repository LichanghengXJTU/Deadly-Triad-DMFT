From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0082_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gam Bbatch sig_pi : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (P : Param4) (phis psi : Vec)
         (feta rho delv ract ibase feta2 etaw etap etaf : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gam * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gam * dot N w (phi s_next))) /\
    (((etaw / (Bbatch * sqrt (INR N))) *
        (feta * rho * delv * dot N (p4_w P) phis)
      + (etap / (Bbatch * sqrt (INR M))) *
        (feta * force_pi sig_pi rho delv ract * dot M (p4_pi P) psi)
      + (etaf / (Bbatch * sqrt (INR M))) *
        ((ibase + gam * rho * feta - feta2) * dot M (p4_aux P) psi)
      + 0 * dot M (p4_mu P) psi)
      =
      (etaw * feta * rho * delv * dot N (p4_w P) phis) / (Bbatch * sqrt (INR N))
      + (etap * feta * force_pi sig_pi rho delv ract * dot M (p4_pi P) psi) /
        (Bbatch * sqrt (INR M))
      + (etaf * (ibase + gam * rho * feta - feta2) * dot M (p4_aux P) psi) /
        (Bbatch * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M gam Bbatch sig_pi phi w w_R s s_next P phis psi
         feta rho delv ract ibase feta2 etaw etap etaf HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gam phi w w_R s s_next HN).
  - assert (HsNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    unfold force_pi.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra).
Qed.
