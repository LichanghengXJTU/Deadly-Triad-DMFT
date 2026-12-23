From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0150_step02_dirac_embedding_and_td_decomp :
  forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
    (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
    (s s_next : nat)
    (Bbatch etaw etapi k0 sig_pi rho Delta R_act phiw psipi : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    ((sqrt Bbatch * (etaw / (Bbatch * sqrt (INR N)))) * sqrt Bbatch *
       (rho * Delta * phiw)
     + (etapi / (Bbatch * sqrt (INR M))) *
       (k0 * force_pi sig_pi rho Delta R_act * psipi) =

     Bbatch * (etaw / (Bbatch * sqrt (INR N))) *
       (rho * Delta * phiw)
     + (etapi * k0 * rho * Delta * R_act * psipi) /
       (Bbatch * sqrt (INR M) * sig_pi ^ 2)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         Bbatch etaw etapi k0 sig_pi rho Delta R_act phiw psipi
         HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    set (sb := sqrt Bbatch).
    assert (Hsb_sq : sb * sb = Bbatch).
    { unfold sb. apply sqrt_sqrt. lra. }
    assert (Hsb_pos : 0 < sb).
    { unfold sb. apply sqrt_lt_R0. lra. }
    assert (HsN_pos : 0 < sqrt (INR N)).
    { apply sqrt_lt_R0. lra. }
    assert (HsM_pos : 0 < sqrt (INR M)).
    { apply sqrt_lt_R0. lra. }
    rewrite <- Hsb_sq.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq;
           repeat apply Rmult_lt_0_compat;
           try assumption; try lra; try nra).
Qed.
