From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0049_step02_dirac_embedding_and_td_decomp :
  forall (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    forall (etaw etapi Bbatch Ndim Mdim kc ka rho Delta Ract sigpi phiSec psiSec : R),
    0 < Bbatch ->
    0 < Ndim ->
    0 < Mdim ->
    sigpi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((etaw / (Bbatch * sqrt Ndim)) * (kc * rho * Delta * phiSec) =
       (sqrt Bbatch * (etaw / (Bbatch * sqrt Ndim))) * kc * rho * Delta * phiSec / sqrt Bbatch) /\
    ((etapi / (Bbatch * sqrt Mdim)) * (ka * force_pi sigpi rho Delta Ract * psiSec) =
       (sqrt Bbatch * (etapi / (Bbatch * sqrt Mdim))) * ka * force_pi sigpi rho Delta Ract * psiSec / sqrt Bbatch).
Proof.
  intros t1 t2 G N gamma phi w w_R s s_next HN
         etaw etapi Bbatch Ndim Mdim kc ka rho Delta Ract sigpi phiSec psiSec
         HB HNdim HMdim Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HBnz : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsN : sqrt Ndim <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HNdim. }
    assert (HBsN : Bbatch * sqrt Ndim <> 0).
    { apply Rmult_integral_contrapositive; split; [exact HBnz | exact HsN]. }
    assert (HsB : sqrt Bbatch <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HB. }
    assert (Hmain : Bbatch * sqrt Ndim * sqrt Bbatch <> 0).
    { apply Rmult_integral_contrapositive; split; [exact HBsN | exact HsB]. }
    field; repeat split; assumption.
  - assert (HBnz : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsM : sqrt Mdim <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HMdim. }
    assert (HBsM : Bbatch * sqrt Mdim <> 0).
    { apply Rmult_integral_contrapositive; split; [exact HBnz | exact HsM]. }
    assert (HsB : sqrt Bbatch <> 0).
    { apply Rgt_not_eq. apply sqrt_lt_R0. exact HB. }
    assert (Hsig2 : sigpi ^ 2 <> 0).
    { replace (sigpi ^ 2) with (sigpi * sigpi) by ring.
      apply Rmult_integral_contrapositive; split; exact Hsig. }
    assert (HBsMB : Bbatch * sqrt Mdim * sqrt Bbatch <> 0).
    { apply Rmult_integral_contrapositive; split; [exact HBsM | exact HsB]. }
    assert (Hmain : Bbatch * sqrt Mdim * sqrt Bbatch * sigpi ^ 2 <> 0).
    { apply Rmult_integral_contrapositive; split; [exact HBsMB | exact Hsig2]. }
    unfold force_pi.
    field; repeat split; assumption.
Qed.
