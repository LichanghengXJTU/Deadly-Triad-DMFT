From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step02_neq_mul : forall a b : R, a <> 0 -> b <> 0 -> a * b <> 0.
Proof.
  intros a b Ha Hb Hab.
  destruct (Rmult_integral a b Hab) as [H0 | H0].
  - exact (Ha H0).
  - exact (Hb H0).
Qed.

Definition step02_cw (etaw Bbatch Ndim : R) : R :=
  etaw / (Bbatch * sqrt Ndim).

Definition step02_kw (etaw Bbatch Ndim : R) : R :=
  etaw / (sqrt Bbatch * sqrt Ndim).

Definition step02_cpi (etapi Bbatch Mdim : R) : R :=
  etapi / (Bbatch * sqrt Mdim).

Definition step02_ceta (etaf Bbatch Mdim : R) : R :=
  etaf / (Bbatch * sqrt Mdim).

Definition step02_Fw (fstar rhob Deltab : R) : R :=
  fstar * rhob * Deltab.

Definition step02_Fpi (fetaS sigpi rhob Deltab Ract : R) : R :=
  fetaS * force_pi sigpi rhob Deltab Ract.

Definition step02_Feta (iv gamma rhob fetaS fetaP : R) : R :=
  iv + gamma * rhob * fetaS - fetaP.

Lemma step02_cw_kw_diff_raw : forall (etaw B sB N : R),
  sB <> 0 -> 0 < N -> B = sB * sB ->
  etaw / (sB * sqrt N) - sB * (etaw / (B * sqrt N)) = 0.
Proof.
  intros etaw B sB N HsB HN HB_eq.
  assert (HNnz : N <> 0) by lra.
  assert (HsN : sqrt N <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HsBsB : sB * sB <> 0) by (apply step02_neq_mul; assumption).
  assert (HsBsN : sB * sqrt N <> 0) by (apply step02_neq_mul; assumption).
  assert (HsBsBsN : (sB * sB) * sqrt N <> 0) by (apply step02_neq_mul; [exact HsBsB | exact HsN]).
  rewrite HB_eq.
  field; repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma step02_batch_w_diff_raw : forall (etaw B sB N F : R),
  sB <> 0 -> 0 < N -> B = sB * sB ->
  B * (etaw / (B * sqrt N)) * F - sB * (etaw / (sB * sqrt N)) * F = 0.
Proof.
  intros etaw B sB N F HsB HN HB_eq.
  assert (HNnz : N <> 0) by lra.
  assert (HsN : sqrt N <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HsBsB : sB * sB <> 0) by (apply step02_neq_mul; assumption).
  assert (HsBsN : sB * sqrt N <> 0) by (apply step02_neq_mul; assumption).
  assert (HsBsBsN : (sB * sB) * sqrt N <> 0) by (apply step02_neq_mul; [exact HsBsB | exact HsN]).
  rewrite HB_eq.
  field; repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma step02_pi_diff_raw : forall (etapi B M fetaS rhob Deltab Ract sigpi : R),
  0 < B -> 0 < M -> sigpi <> 0 ->
  etapi / (B * sqrt M) * (fetaS * (rhob * Deltab * Ract / sigpi ^ 2))
  - (etapi / (B * sqrt M)) * (fetaS * rhob * Deltab * Ract) * (1 / sigpi ^ 2) = 0.
Proof.
  intros etapi B M fetaS rhob Deltab Ract sigpi HB HM Hsig.
  assert (HBnz : B <> 0) by lra.
  assert (HsM : sqrt M <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HBM : B * sqrt M <> 0) by (apply step02_neq_mul; assumption).
  assert (Hsig2 : sigpi * sigpi <> 0) by (apply step02_neq_mul; assumption).
  replace (sigpi ^ 2) with (sigpi * sigpi) by ring.
  field; repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma step02_eta_diff_raw : forall (etaf B M iv gamma rhob fetaS fetaP : R),
  0 < B -> 0 < M ->
  etaf / (B * sqrt M) * (iv + gamma * rhob * fetaS - fetaP)
  - (etaf * iv / (B * sqrt M) + etaf * gamma * rhob * fetaS / (B * sqrt M) - etaf * fetaP / (B * sqrt M)) = 0.
Proof.
  intros etaf B M iv gamma rhob fetaS fetaP HB HM.
  assert (HBnz : B <> 0) by lra.
  assert (HsM : sqrt M <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  assert (HBM : B * sqrt M <> 0) by (apply step02_neq_mul; assumption).
  field; repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Theorem v0097_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (HN : 0 < INR N) (gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (etaw etapi etaf Bbatch Ndim Mdim sigpi : R)
         (fstar fetaS rhob Deltab Ract iv fetaP : R)
         (HB : 0 < Bbatch) (HNB : 0 < Ndim) (HM : 0 < Mdim)
         (Hsig : sigpi <> 0),
    (dirac_eval t1
       (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s)
          + gamma * dot N w (phi s_next)))
    /\
    ((step02_kw etaw Bbatch Ndim
        - sqrt Bbatch * step02_cw etaw Bbatch Ndim)
     + (Bbatch * step02_cw etaw Bbatch Ndim * step02_Fw fstar rhob Deltab
        - sqrt Bbatch * step02_kw etaw Bbatch Ndim * step02_Fw fstar rhob Deltab)
     + (step02_cpi etapi Bbatch Mdim * step02_Fpi fetaS sigpi rhob Deltab Ract
        - (etapi / (Bbatch * sqrt Mdim))
          * (fetaS * rhob * Deltab * Ract) * (1 / sigpi ^ 2))
     + (step02_ceta etaf Bbatch Mdim * step02_Feta iv gamma rhob fetaS fetaP
        - (etaf * iv / (Bbatch * sqrt Mdim)
           + etaf * gamma * rhob * fetaS / (Bbatch * sqrt Mdim)
           - etaf * fetaP / (Bbatch * sqrt Mdim)))
     = 0).
Proof.
  intros Y1 Y2 t1 t2 G N HN gamma phi w w_R s s_next
         etaw etapi etaf Bbatch Ndim Mdim sigpi
         fstar fetaS rhob Deltab Ract iv fetaP
         HB HNB HM Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp.
    exact HN.
  - unfold step02_kw, step02_cw, step02_ceta, step02_Fw, step02_cpi,
           step02_Fpi, step02_Feta, force_pi.
    assert (HsB : sqrt Bbatch <> 0)
      by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HB_eq : Bbatch = sqrt Bbatch * sqrt Bbatch)
      by (symmetry; apply sqrt_sqrt; lra).
    rewrite (step02_cw_kw_diff_raw etaw Bbatch (sqrt Bbatch) Ndim HsB HNB HB_eq).
    rewrite (step02_batch_w_diff_raw etaw Bbatch (sqrt Bbatch) Ndim
                                       (fstar * rhob * Deltab) HsB HNB HB_eq).
    rewrite (step02_pi_diff_raw etapi Bbatch Mdim fetaS rhob Deltab Ract sigpi HB HM Hsig).
    rewrite (step02_eta_diff_raw etaf Bbatch Mdim iv gamma rhob fetaS fetaP HB HM).
    ring.
Qed.
