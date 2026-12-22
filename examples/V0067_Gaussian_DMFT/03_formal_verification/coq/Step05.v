From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import
  Step01_03_MicroFGF_Dirac_Fourier
  Step04_06_GaussFeature_OP_MacroAction
  Step07_08_Saddle_Causality_HST
  Step09_10_TiltedWick_ClosedEvolution
  Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.

Open Scope R_scope.

Definition step05_invB (B : nat) : R := / INR B.
Definition step05_half : R := / 2.

Definition step05_avg (B : nat) (f : Vec) : R :=
  step05_invB B * sumN B f.

Definition step05_HDD (B : nat) (hD : Vec) : R :=
  step05_avg B (fun b => hD b * hD b).

Definition step05_Htt (B : nat) (ht : Vec) : R :=
  step05_avg B (fun b => ht b * ht b).

Definition step05_HDt (B : nat) (hD ht : Vec) : R :=
  step05_avg B (fun b => hD b * ht b).

Definition step05_U (B : nat) (g h : Vec) : R :=
  step05_avg B (fun b => g b * h b).

Definition step05_Q (B : nat) (g h : Vec) : R :=
  step05_avg B (fun b => g b * h b).

Definition step05_compact_poly
    (Kww Kwp Kwm Kpp Kpm Kmm : R)
    (Gw Gp Gm hD ht : Vec) (b : nat) : R :=
  Kww * ((Gw b + ht b - hD b) * (Gw b + ht b - hD b))
  + Kpp * (Gp b * Gp b)
  + Kmm * (Gm b * Gm b)
  + 2 * Kwp * ((Gw b + ht b - hD b) * Gp b)
  + 2 * Kwm * ((Gw b + ht b - hD b) * Gm b)
  + 2 * Kpm * (Gp b * Gm b).

Definition step05_expanded_poly
    (Kww Kwp Kwm Kpp Kpm Kmm : R)
    (Gw Gp Gm hD ht : Vec) (b : nat) : R :=
  Kww * (Gw b * Gw b)
  + Kww * (ht b * ht b)
  + Kww * (hD b * hD b)
  + (2 * Kww) * (Gw b * ht b)
  + (- (2 * Kww)) * (Gw b * hD b)
  + (- (2 * Kww)) * (hD b * ht b)
  + Kpp * (Gp b * Gp b)
  + Kmm * (Gm b * Gm b)
  + (2 * Kwp) * (Gw b * Gp b)
  + (2 * Kwp) * (Gp b * ht b)
  + (- (2 * Kwp)) * (Gp b * hD b)
  + (2 * Kwm) * (Gw b * Gm b)
  + (2 * Kwm) * (Gm b * ht b)
  + (- (2 * Kwm)) * (Gm b * hD b)
  + (2 * Kpm) * (Gp b * Gm b).

Definition step05_S_compact
    (B : nat) (Kww Kwp Kwm Kpp Kpm Kmm : R)
    (Gw Gp Gm hD ht : Vec) : R :=
  - (step05_half * step05_invB B *
       sumN B (step05_compact_poly Kww Kwp Kwm Kpp Kpm Kmm Gw Gp Gm hD ht)).

Definition step05_S_grouped
    (B : nat) (Kww Kwp Kwm Kpp Kpm Kmm : R)
    (Gw Gp Gm hD ht : Vec) : R :=
  - (Kww * (step05_U B Gw ht - step05_U B Gw hD)
     + Kwp * (step05_U B Gp ht - step05_U B Gp hD)
     + Kwm * (step05_U B Gm ht - step05_U B Gm hD))
  - (Kww * step05_half) *
      (step05_HDD B hD + step05_Htt B ht - 2 * step05_HDt B hD ht)
  - (step05_half *
      (Kww * step05_Q B Gw Gw
       + Kpp * step05_Q B Gp Gp
       + Kmm * step05_Q B Gm Gm
       + 2 * Kwp * step05_Q B Gw Gp
       + 2 * Kwm * step05_Q B Gw Gm
       + 2 * Kpm * step05_Q B Gp Gm)).

Lemma step05_sum_expansion :
  forall (B : nat) (Kww Kwp Kwm Kpp Kpm Kmm : R)
         (Gw Gp Gm hD ht : Vec),
    sumN B (step05_compact_poly Kww Kwp Kwm Kpp Kpm Kmm Gw Gp Gm hD ht)
    = Kww * sumN B (fun b => Gw b * Gw b)
      + Kww * sumN B (fun b => ht b * ht b)
      + Kww * sumN B (fun b => hD b * hD b)
      + (2 * Kww) * sumN B (fun b => Gw b * ht b)
      + (- (2 * Kww)) * sumN B (fun b => Gw b * hD b)
      + (- (2 * Kww)) * sumN B (fun b => hD b * ht b)
      + Kpp * sumN B (fun b => Gp b * Gp b)
      + Kmm * sumN B (fun b => Gm b * Gm b)
      + (2 * Kwp) * sumN B (fun b => Gw b * Gp b)
      + (2 * Kwp) * sumN B (fun b => Gp b * ht b)
      + (- (2 * Kwp)) * sumN B (fun b => Gp b * hD b)
      + (2 * Kwm) * sumN B (fun b => Gw b * Gm b)
      + (2 * Kwm) * sumN B (fun b => Gm b * ht b)
      + (- (2 * Kwm)) * sumN B (fun b => Gm b * hD b)
      + (2 * Kpm) * sumN B (fun b => Gp b * Gm b).
Proof.
  intros B Kww Kwp Kwm Kpp Kpm Kmm Gw Gp Gm hD ht.
  transitivity
    (sumN B
      (step05_expanded_poly Kww Kwp Kwm Kpp Kpm Kmm Gw Gp Gm hD ht)).
  - apply sumN_ext. intros b Hb.
    unfold step05_compact_poly, step05_expanded_poly.
    ring.
  - unfold step05_expanded_poly.
    repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    reflexivity.
Qed.

Lemma step05_Q_scale :
  forall (B : nat) (c d : R) (f g : Vec),
    step05_Q B (fun b => c * f b) (fun b => d * g b)
    = (c * d) * step05_Q B f g.
Proof.
  intros B c d f g.
  unfold step05_Q, step05_avg.
  assert (H : sumN B (fun b => (c * f b) * (d * g b))
              = (c * d) * sumN B (fun b => f b * g b)).
  { transitivity (sumN B (fun b => (c * d) * (f b * g b))).
    - apply sumN_ext. intros b Hb. ring.
    - rewrite sumN_scale_l. reflexivity. }
  rewrite H.
  ring.
Qed.

Lemma step05_group_identity_vars :
  forall (A H : R)
    (Kww Kwp Kwm Kpp Kpm Kmm : R)
    (Sww Stt SDD Swt SwD SDt Spp Smm Swp Spt SpD Swm Smt SmD Spm : R),
    H = / 2 ->
    - (H * A *
        (Kww * Sww + Kww * Stt + Kww * SDD
         + (2 * Kww) * Swt + (- (2 * Kww)) * SwD + (- (2 * Kww)) * SDt
         + Kpp * Spp + Kmm * Smm
         + (2 * Kwp) * Swp + (2 * Kwp) * Spt + (- (2 * Kwp)) * SpD
         + (2 * Kwm) * Swm + (2 * Kwm) * Smt + (- (2 * Kwm)) * SmD
         + (2 * Kpm) * Spm))
    =
    - (Kww * (A * Swt - A * SwD)
       + Kwp * (A * Spt - A * SpD)
       + Kwm * (A * Smt - A * SmD))
    - (Kww * H) * (A * SDD + A * Stt - 2 * (A * SDt))
    - (H * (Kww * (A * Sww) + Kpp * (A * Spp) + Kmm * (A * Smm)
            + 2 * Kwp * (A * Swp) + 2 * Kwm * (A * Swm) + 2 * Kpm * (A * Spm))).
Proof.
  intros. subst H.
  field; lra.
Qed.

Theorem v0067_step05_grouped_order_parameters :
  forall (B : nat) (Kww Kwp Kwm Kpp Kpm Kmm : R)
         (kc ka km : R) (Gw Gp Gm hD ht : Vec),
    (0 < B)%nat ->
    step05_S_compact B Kww Kwp Kwm Kpp Kpm Kmm Gw Gp Gm hD ht
    = step05_S_grouped B Kww Kwp Kwm Kpp Kpm Kmm Gw Gp Gm hD ht
    /\
    step05_Q B (fun b => kc * Gw b) (fun b => kc * Gw b)
      = (kc * kc) * step05_Q B Gw Gw
    /\
    step05_Q B (fun b => kc * Gw b) (fun b => ka * Gp b)
      = (kc * ka) * step05_Q B Gw Gp
    /\
    step05_Q B (fun b => kc * Gw b) (fun b => km * Gm b)
      = (kc * km) * step05_Q B Gw Gm
    /\
    step05_Q B (fun b => ka * Gp b) (fun b => ka * Gp b)
      = (ka * ka) * step05_Q B Gp Gp
    /\
    step05_Q B (fun b => ka * Gp b) (fun b => km * Gm b)
      = (ka * km) * step05_Q B Gp Gm
    /\
    step05_Q B (fun b => km * Gm b) (fun b => km * Gm b)
      = (km * km) * step05_Q B Gm Gm.
Proof.
  intros B Kww Kwp Kwm Kpp Kpm Kmm kc ka km Gw Gp Gm hD ht HB.
  repeat split.
  - unfold step05_S_compact, step05_S_grouped.
    rewrite step05_sum_expansion.
    unfold step05_U, step05_Q, step05_HDD, step05_Htt, step05_HDt, step05_avg.
    apply (step05_group_identity_vars
             (step05_invB B) step05_half
             Kww Kwp Kwm Kpp Kpm Kmm
             (sumN B (fun b => Gw b * Gw b))
             (sumN B (fun b => ht b * ht b))
             (sumN B (fun b => hD b * hD b))
             (sumN B (fun b => Gw b * ht b))
             (sumN B (fun b => Gw b * hD b))
             (sumN B (fun b => hD b * ht b))
             (sumN B (fun b => Gp b * Gp b))
             (sumN B (fun b => Gm b * Gm b))
             (sumN B (fun b => Gw b * Gp b))
             (sumN B (fun b => Gp b * ht b))
             (sumN B (fun b => Gp b * hD b))
             (sumN B (fun b => Gw b * Gm b))
             (sumN B (fun b => Gm b * ht b))
             (sumN B (fun b => Gm b * hD b))
             (sumN B (fun b => Gp b * Gm b))).
    reflexivity.
  - rewrite (step05_Q_scale B kc kc Gw Gw).
    reflexivity.
  - rewrite (step05_Q_scale B kc ka Gw Gp).
    reflexivity.
  - rewrite (step05_Q_scale B kc km Gw Gm).
    reflexivity.
  - rewrite (step05_Q_scale B ka ka Gp Gp).
    reflexivity.
  - rewrite (step05_Q_scale B ka km Gp Gm).
    reflexivity.
  - rewrite (step05_Q_scale B km km Gm Gm).
    reflexivity.
Qed.
