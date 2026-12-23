From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_sum3 (B : nat) (fa fb fc : Vec) : R :=
  sumN B fa + sumN B fb + sumN B fc.

Definition Step05_dot3sum (B : nat) (x fa fb fc : Vec) : R :=
  dot B x fa + dot B x fb + dot B x fc.

Definition Step05_S_total (B : nat)
    (FwD FwT FpD FpT FmD FmT : Vec) : R :=
  Step05_sum3 B FwD FpD FmD + Step05_sum3 B FwT FpT FmT.

Definition Step05_X_total (B : nat) (xD xT : Vec)
    (FwD FwT FpD FpT FmD FmT : Vec) : R :=
  Step05_dot3sum B xD FwD FpD FmD +
  Step05_dot3sum B xT FwT FpT FmT.

Definition Step05_Qbase (B : nat)
    (aD aT cD cT : Vec) : R :=
  dot B aD cD + dot B aT cT.

Definition Step05_Qpair (B : nat) (invB : R)
    (aD aT cD cT : Vec) : R :=
  invB * Step05_Qbase B aD aT cD cT.

Definition Step05_Qtotal (B : nat) (invB : R)
    (FwD FwT FpD FpT FmD FmT : Vec) : R :=
  invB *
    (Step05_Qbase B FwD FwT FwD FwT
     + Step05_Qbase B FpD FpT FpD FpT
     + Step05_Qbase B FmD FmT FmD FmT
     + 2 * (Step05_Qbase B FwD FwT FpD FpT
            + Step05_Qbase B FwD FwT FmD FmT
            + Step05_Qbase B FpD FpT FmD FmT)).

Definition Step05_sqsum3 (B : nat) (fa fb fc : Vec) : R :=
  sumN B (fun b => (fa b + fb b + fc b) ^ 2).

Definition Step05_Htotal (invB S : R) : R :=
  invB * (S * S).

Definition Step05_Utotal (invsB X : R) : R :=
  invsB * X.

Definition Step05_Scompact (B : nat) (half : R) (xD xT : Vec)
    (FwD FwT FpD FpT FmD FmT : Vec) : R :=
  (- half) *
    ((Step05_S_total B FwD FwT FpD FpT FmD FmT) ^ 2
     + (Step05_X_total B xD xT FwD FwT FpD FpT FmD FmT) ^ 2
     + Step05_sqsum3 B FwD FpD FmD
     + Step05_sqsum3 B FwT FpT FmT).

Definition Step05_Sgrouped (Bbatch : R) (half invB invsB : R) (B : nat)
    (xD xT : Vec) (FwD FwT FpD FpT FmD FmT : Vec) : R :=
  (- (Bbatch * half)) *
    (Step05_Htotal invB (Step05_S_total B FwD FwT FpD FpT FmD FmT)
     + (Step05_Utotal invsB
          (Step05_X_total B xD xT FwD FwT FpD FpT FmD FmT)) ^ 2
     + Step05_Qtotal B invB FwD FwT FpD FpT FmD FmT).

Lemma Step05_sumN_lin3 : forall (B : nat) (f g h : nat -> R),
  sumN B (fun b => f b + g b + h b) =
  sumN B f + sumN B g + sumN B h.
Proof.
  intros B f g h.
  rewrite sumN_plus.
  rewrite sumN_plus.
  reflexivity.
Qed.

Lemma Step05_sumN_sq3 : forall (B : nat) (u v w : Vec),
  sumN B (fun b => (u b + v b + w b) ^ 2) =
    sumN B (fun b => u b * u b)
    + sumN B (fun b => v b * v b)
    + sumN B (fun b => w b * w b)
    + 2 * (sumN B (fun b => u b * v b)
           + sumN B (fun b => u b * w b)
           + sumN B (fun b => v b * w b)).
Proof.
  intros B u v w.
  transitivity
    (sumN B (fun b =>
      u b * u b + v b * v b + w b * w b
      + 2 * (u b * v b + u b * w b + v b * w b))).
  { apply sumN_ext. intros b Hb. ring. }
  rewrite sumN_plus.
  rewrite sumN_scale_l.
  repeat rewrite Step05_sumN_lin3.
  ring.
Qed.

Lemma Step05_dot_scale_both : forall (B : nat) (c d : R) (u v : Vec),
  dot B (fun j => c * u j) (fun j => d * v j) = c * d * dot B u v.
Proof.
  intros B c d u v.
  unfold dot.
  rewrite <- (sumN_scale_l B (c * d) (fun j => u j * v j)).
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma Step05_Qbase_scaled_both : forall (B : nat) (c d : R)
    (aD aT bD bT : Vec),
  Step05_Qbase B
    (fun j => c * aD j) (fun j => c * aT j)
    (fun j => d * bD j) (fun j => d * bT j) =
  c * d * Step05_Qbase B aD aT bD bT.
Proof.
  intros B c d aD aT bD bT.
  unfold Step05_Qbase.
  repeat rewrite Step05_dot_scale_both.
  ring.
Qed.

Lemma Step05_Qpair_scaled : forall (B : nat) (invB c d : R)
    (aD aT bD bT : Vec),
  Step05_Qpair B invB
    (fun j => c * aD j) (fun j => c * aT j)
    (fun j => d * bD j) (fun j => d * bT j) =
  c * d * Step05_Qpair B invB aD aT bD bT.
Proof.
  intros B invB c d aD aT bD bT.
  unfold Step05_Qpair.
  rewrite Step05_Qbase_scaled_both.
  ring.
Qed.

Lemma Step05_Qtotal_eq_sq : forall (B : nat) (invB : R)
    (FwD FwT FpD FpT FmD FmT : Vec),
  Step05_Qtotal B invB FwD FwT FpD FpT FmD FmT =
  invB * (Step05_sqsum3 B FwD FpD FmD
          + Step05_sqsum3 B FwT FpT FmT).
Proof.
  intros B invB FwD FwT FpD FpT FmD FmT.
  unfold Step05_Qtotal, Step05_Qbase, Step05_sqsum3, dot.
  repeat rewrite Step05_sumN_sq3.
  ring.
Qed.

Lemma Step05_group_algebra : forall
    (Bbatch invB invsB half S X QD QT : R),
  2 * half = 1 ->
  Bbatch * invB = 1 ->
  invsB * invsB = invB ->
  (- half) * (S ^ 2 + X ^ 2 + QD + QT) =
  (- (Bbatch * half)) *
    (invB * (S * S) + (invsB * X) ^ 2 + invB * (QD + QT)).
Proof.
  intros Bbatch invB invsB half S X QD QT Hhalf HB Hsqrt.
  assert (HX : (invsB * X) ^ 2 = invB * X ^ 2).
  { rewrite <- Hsqrt. ring. }
  rewrite HX.
  assert (HP :
    Bbatch * (invB * (S * S) + invB * X ^ 2 + invB * (QD + QT)) =
    S * S + X ^ 2 + (QD + QT)).
  { replace
      (Bbatch * (invB * (S * S) + invB * X ^ 2 + invB * (QD + QT)))
      with ((Bbatch * invB) * (S * S + X ^ 2 + (QD + QT))) by ring.
    rewrite HB. ring. }
  replace
    ((- (Bbatch * half)) *
      (invB * (S * S) + invB * X ^ 2 + invB * (QD + QT)))
    with ((- half) *
      (Bbatch * (invB * (S * S) + invB * X ^ 2 + invB * (QD + QT))))
    by ring.
  rewrite HP.
  ring.
Qed.

Theorem v0143_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (Bbatch invB invsB half : R)
    (xD xT FwD FwT FpD FpT FmD FmT : Vec)
    (kc ka Rww Rpp Rwp Rwm Rpm : R)
    (GwD GwT GpD GpT GmD GmT : Vec),
    2 * half = 1 ->
    Bbatch * invB = 1 ->
    invsB * invsB = invB ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma
       cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma
              w_R (p_w X)
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma
              w_R (p_w X) (p_pi X) (p_mu X)
        - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2)
              (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma
              w_R (p_w X) (p_w Xhat)
        - (cw * Fw) * ytau * r_wtau N M KB inv_sM
              (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma
              w_R (p_w X) (p_pi Xhat)
        - (cpi * Fpi) * ytau * r_pitau M KB inv_sM
              (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma
              w_R (p_w X) (p_mu Xhat)
        - (cmu * Fmu) * ytau * r_mutau M KB inv_sM
              (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB)
              (p_w Xhat) (p_w Xhat)
        - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB)
              (p_pi Xhat) (p_pi Xhat)
        - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB)
              (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
              (p_w Xhat) (p_pi Xhat)
        - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
              (p_w Xhat) (p_mu Xhat)
        - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
              (p_pi Xhat) (p_mu Xhat)))
    /\
    (Step05_Scompact B half xD xT FwD FwT FpD FpT FmD FmT =
     Step05_Sgrouped Bbatch half invB invsB B xD xT
       FwD FwT FpD FpT FmD FmT)
    /\
    (Rww + Step05_Qpair B invB
        (fun b : nat => kc * GwD b) (fun b : nat => kc * GwT b)
        (fun b : nat => kc * GwD b) (fun b : nat => kc * GwT b)
     = Rww + kc ^ 2 *
        Step05_Qpair B invB GwD GwT GwD GwT)
    /\
    (Rpp + Step05_Qpair B invB
        (fun b : nat => ka * GpD b) (fun b : nat => ka * GpT b)
        (fun b : nat => ka * GpD b) (fun b : nat => ka * GpT b)
     = Rpp + ka ^ 2 *
        Step05_Qpair B invB GpD GpT GpD GpT)
    /\
    (Rwp + Step05_Qpair B invB
        (fun b : nat => kc * GwD b) (fun b : nat => kc * GwT b)
        (fun b : nat => ka * GpD b) (fun b : nat => ka * GpT b)
     = Rwp + kc * ka *
        Step05_Qpair B invB GwD GwT GpD GpT)
    /\
    (Rwm + Step05_Qpair B invB
        (fun b : nat => kc * GwD b) (fun b : nat => kc * GwT b)
        (fun b : nat => 1 * GmD b) (fun b : nat => 1 * GmT b)
     = Rwm + kc *
        Step05_Qpair B invB GwD GwT GmD GmT)
    /\
    (Rpm + Step05_Qpair B invB
        (fun b : nat => ka * GpD b) (fun b : nat => ka * GpT b)
        (fun b : nat => 1 * GmD b) (fun b : nat => 1 * GmT b)
     = Rpm + ka *
        Step05_Qpair B invB GpD GpT GmD GmT).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma
      cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - unfold Step05_Scompact, Step05_Sgrouped, Step05_Htotal, Step05_Utotal.
    rewrite Step05_Qtotal_eq_sq.
    apply Step05_group_algebra.
    all: assumption.
  - rewrite Step05_Qpair_scaled. ring.
  - rewrite Step05_Qpair_scaled. ring.
  - rewrite Step05_Qpair_scaled. ring.
  - rewrite Step05_Qpair_scaled. ring.
  - rewrite Step05_Qpair_scaled. ring.
Qed.
