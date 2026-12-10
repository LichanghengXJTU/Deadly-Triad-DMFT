From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Lemma v0011_step02_scaling_aux :
  forall (B N etaw sigpi rhoVal delVal phiVal Rres psiVal ka sb sn : R),
    sb <> 0 ->
    sn <> 0 ->
    sigpi <> 0 ->
    sb * sb = B ->
    sn * sn = N ->
    sb * (etaw / (B * sn)) +
    (etaw / (B * sn)) * B * (ka * rhoVal * delVal * phiVal) +
    ka * rhoVal * delVal * (Rres / (sigpi * sigpi)) * psiVal =
    etaw / (sb * sn) +
    (etaw / (sb * sn)) * sb * (ka * rhoVal * delVal * phiVal) +
    (ka / (sigpi * sigpi)) * rhoVal * delVal * Rres * psiVal.
Proof.
  intros B N etaw sigpi rhoVal delVal phiVal Rres psiVal ka sb sn
         Hsb0 Hsn0 Hsig HBsq HNsq.
  rewrite <- HBsq.
  field; try assumption; nra.
Qed.

Theorem v0011_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (Bbatch Ndim sigpi etaw rhoVal delVal phiVal Rres psiVal ka : R),
    0 < INR N ->
    0 < Bbatch ->
    0 < Ndim ->
    sigpi <> 0 ->
    and (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
      (and (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
            / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
        (and (ka * rhoVal * delVal * (Rres / (sigpi * sigpi)) * psiVal =
              (ka / (sigpi * sigpi)) * rhoVal * delVal * Rres * psiVal)
          (sqrt Bbatch * (etaw / (Bbatch * sqrt Ndim)) +
           (etaw / (Bbatch * sqrt Ndim)) * Bbatch * (ka * rhoVal * delVal * phiVal) +
           ka * rhoVal * delVal * (Rres / (sigpi * sigpi)) * psiVal =
           etaw / (sqrt Bbatch * sqrt Ndim) +
           (etaw / (sqrt Bbatch * sqrt Ndim)) * sqrt Bbatch * (ka * rhoVal * delVal * phiVal) +
           (ka / (sigpi * sigpi)) * rhoVal * delVal * Rres * psiVal))).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next
         Bbatch Ndim sigpi etaw rhoVal delVal phiVal Rres psiVal ka
         Hn HB HN Hsig.
  split.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next Hn).
    + split.
      * field; try assumption; nra.
      * assert (Hsbpos : 0 < sqrt Bbatch) by (apply sqrt_lt_R0; lra).
        assert (Hsnpos : 0 < sqrt Ndim) by (apply sqrt_lt_R0; lra).
        apply (v0011_step02_scaling_aux Bbatch Ndim etaw sigpi rhoVal delVal phiVal Rres psiVal ka
                 (sqrt Bbatch) (sqrt Ndim)).
        { lra. }
        { lra. }
        { exact Hsig. }
        { apply sqrt_sqrt; lra. }
        { apply sqrt_sqrt; lra. }
Qed.
