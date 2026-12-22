From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_resKw (Bbatch sB sN etaw : R) : R :=
  sB * (etaw / (Bbatch * sN)) - etaw / (sB * sN).

Definition Step02_resFpi
    (Bbatch sM sigpi etapi xs rho Delta rres psival : R) : R :=
  (etapi / (Bbatch * sM)) * (1 + xs / 2) * rho * Delta * rres * psival / (sigpi ^ 2)
  - (etapi * rho * Delta * rres * psival / (Bbatch * sM * sigpi ^ 2)
     + etapi * xs * rho * Delta * rres * psival / (2 * Bbatch * sM * sigpi ^ 2)).

Definition Step02_resFeta
    (Bbatch sM Mdim gamma etaf etan idyn rho psic psip : R) : R :=
  (etaf / (Bbatch * sM)) *
    (idyn + gamma * rho * (1 + etan * psic / sM) - (1 + etan * psip / sM)) * psip
  - (etaf * psip * (idyn - 1 - etan * psip / sM) / (Bbatch * sM)
     + gamma * rho * etaf * psip / (Bbatch * sM)
     + gamma * rho * etaf * psip * etan * psic / (Bbatch * Mdim)).

Theorem v0129_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1)) /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
          (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s)
         + gamma * dot N w (phi s_next))) /\
  (forall (Bbatch sB sN sM Mdim sigpi gamma etaw etapi etaf etan
          xs rho Delta rres psival psic psip idyn : R),
      0 < Bbatch -> 0 < sB -> 0 < sN -> 0 < sM -> 0 < sigpi ->
      sB * sB = Bbatch -> sM * sM = Mdim ->
      Step02_resKw Bbatch sB sN etaw
      + Step02_resFpi Bbatch sM sigpi etapi xs rho Delta rres psival
      + Step02_resFeta Bbatch sM Mdim gamma etaf etan idyn rho psic psip
      = 0).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros Y1 Y2 t1 t2 G.
    exact (eq06_dirac_embedding_elimination t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros Bbatch sB sN sM Mdim sigpi gamma etaw etapi etaf etan
           xs rho Delta rres psival psic psip idyn
           HBpos HsBpos HsNpos HsMpos Hsigpos HsBsq HsMsq.
    unfold Step02_resKw, Step02_resFpi, Step02_resFeta.
    rewrite <- HsBsq.
    rewrite <- HsMsq.
    field; repeat split; try assumption;
      try (apply Rgt_not_eq; nra); try nra; try lra.
Qed.
