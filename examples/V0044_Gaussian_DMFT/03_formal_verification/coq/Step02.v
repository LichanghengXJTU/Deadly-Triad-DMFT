From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w : R) (B N : nat) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition step02_cpi (eta_pi : R) (B M : nat) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition step02_kw (eta_w : R) (B N : nat) : R :=
  sqrt (INR B) * step02_cw eta_w B N.

Definition step02_kpi (eta_pi : R) (B M : nat) : R :=
  sqrt (INR B) * step02_cpi eta_pi B M.

Theorem v0044_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (eta_w eta_pi : R)
         (Fw Fpi : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (step02_cw eta_w B N * sumN B Fw =
       step02_kw eta_w B N * (sumN B Fw / sqrt (INR B))) /\
    (step02_cpi eta_pi B M * sumN B Fpi =
       step02_kpi eta_pi B M * (sumN B Fpi / sqrt (INR B))).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma phi w w_R s s_next eta_w eta_pi Fw Fpi HN HM HB.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hsb_pos : 0 < sqrt (INR B)) by (apply sqrt_lt_R0; exact HB).
    assert (Hsb_ne : sqrt (INR B) <> 0) by (apply Rgt_not_eq; exact Hsb_pos).
    unfold step02_kw, Rdiv.
    set (cw := step02_cw eta_w B N).
    set (S := sumN B Fw).
    assert (Hrw : (sqrt (INR B) * cw) * (S * / sqrt (INR B)) =
                   cw * S * (sqrt (INR B) * / sqrt (INR B))) by ring.
    rewrite Hrw.
    rewrite (Rinv_r (sqrt (INR B)) Hsb_ne).
    ring.
  - assert (Hsb_pos : 0 < sqrt (INR B)) by (apply sqrt_lt_R0; exact HB).
    assert (Hsb_ne : sqrt (INR B) <> 0) by (apply Rgt_not_eq; exact Hsb_pos).
    unfold step02_kpi, Rdiv.
    set (cpi := step02_cpi eta_pi B M).
    set (Spi := sumN B Fpi).
    assert (Hrw : (sqrt (INR B) * cpi) * (Spi * / sqrt (INR B)) =
                   cpi * Spi * (sqrt (INR B) * / sqrt (INR B))) by ring.
    rewrite Hrw.
    rewrite (Rinv_r (sqrt (INR B)) Hsb_ne).
    ring.
Qed.
