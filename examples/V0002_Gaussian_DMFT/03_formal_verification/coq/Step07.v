From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Definition Hstar07 (Hhat dH : R) : R := Hhat + (dH - dH).
Definition Ustar07 (Uhat dU : R) : R := Uhat + (dU - dU).
Definition Qstar07 (Qhat dQ : R) : R := Qhat + (dQ - dQ).
Definition Ucausal07 (dU : R) : R := dU - dU.
Definition LHstar07 (a : R) : R := a - a.
Definition LQstar07 (a : R) : R := a - a.
Definition LUstar07 (I dLU : R) : R := (1 / 2) * I + (dLU - dLU).
Definition sumQ07 (sumH : R) : R := - sumH.
Definition S_pair_reduced07 (sumH Lambda : R) : R :=
  (- (1 / 2)) * (sumH + sumQ07 sumH) + Lambda * (sumH + sumQ07 sumH).

Definition w1_s (s phi11 phi21 c1 c2 : R) : R :=
  (1 / s) * (phi11 * c1 + phi21 * c2).

Definition w2_s (s phi12 phi22 c1 c2 : R) : R :=
  (1 / s) * (phi12 * c1 + phi22 * c2).

Definition Vw1_s (s phi11 phi12 phi21 phi22 c1 c2 : R) : R :=
  (1 / s) * (phi11 * w1_s s phi11 phi21 c1 c2 +
             phi12 * w2_s s phi12 phi22 c1 c2).

Definition Vw2_s (s phi11 phi12 phi21 phi22 c1 c2 : R) : R :=
  (1 / s) * (phi21 * w1_s s phi11 phi21 c1 c2 +
             phi22 * w2_s s phi12 phi22 c1 c2).

Definition K11_N (Ndim phi11 phi12 : R) : R :=
  (1 / Ndim) * (phi11 * phi11 + phi12 * phi12).

Definition K12_N (Ndim phi11 phi12 phi21 phi22 : R) : R :=
  (1 / Ndim) * (phi11 * phi21 + phi12 * phi22).

Definition K21_N (Ndim phi11 phi12 phi21 phi22 : R) : R :=
  (1 / Ndim) * (phi21 * phi11 + phi22 * phi12).

Definition K22_N (Ndim phi21 phi22 : R) : R :=
  (1 / Ndim) * (phi21 * phi21 + phi22 * phi22).

Definition Kcw1_N (Ndim phi11 phi12 phi21 phi22 c1 c2 : R) : R :=
  K11_N Ndim phi11 phi12 * c1 +
  K12_N Ndim phi11 phi12 phi21 phi22 * c2.

Definition Kcw2_N (Ndim phi11 phi12 phi21 phi22 c1 c2 : R) : R :=
  K21_N Ndim phi11 phi12 phi21 phi22 * c1 +
  K22_N Ndim phi21 phi22 * c2.

Lemma kernel_projection_left :
  forall (s Ndim phi11 phi12 phi21 phi22 c1 c2 : R),
    s <> 0 ->
    s * s = Ndim ->
    Vw1_s s phi11 phi12 phi21 phi22 c1 c2 =
    Kcw1_N Ndim phi11 phi12 phi21 phi22 c1 c2.
Proof.
  intros s Ndim phi11 phi12 phi21 phi22 c1 c2 Hs_ne Hs_sq.
  unfold Vw1_s, Kcw1_N, K11_N, K12_N, w1_s, w2_s.
  replace Ndim with (s * s) by lra.
  field; repeat split; nra.
Qed.

Lemma kernel_projection_right :
  forall (s Ndim phi11 phi12 phi21 phi22 c1 c2 : R),
    s <> 0 ->
    s * s = Ndim ->
    Vw2_s s phi11 phi12 phi21 phi22 c1 c2 =
    Kcw2_N Ndim phi11 phi12 phi21 phi22 c1 c2.
Proof.
  intros s Ndim phi11 phi12 phi21 phi22 c1 c2 Hs_ne Hs_sq.
  unfold Vw2_s, Kcw2_N, K21_N, K22_N, w1_s, w2_s.
  replace Ndim with (s * s) by lra.
  field; repeat split; nra.
Qed.

Theorem v0002_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (hHat uHat qHat aH aU dH dU dQ aL dLU I sumH : R)
         (Ndim phi11 phi12 phi21 phi22 c1 c2 : R),
  0 < Ndim ->
  Hstar07 hHat dH - hHat = 0 /\
  Ustar07 uHat dU - uHat = 0 /\
  Qstar07 qHat dQ - qHat = 0 /\
  Ucausal07 dU = 0 /\
  LHstar07 aH = 0 /\
  LQstar07 aU = 0 /\
  LUstar07 I dLU = (1 / 2) * I /\
  sumH + sumQ07 sumH = 0 /\
  S_pair_reduced07 sumH aL = 0 /\
  S_pair_reduced07 sumH aL = (- (1 / 2)) * (sumH + sumQ07 sumH) /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  Vw1_s (sqrt Ndim) phi11 phi12 phi21 phi22 c1 c2 =
    Kcw1_N Ndim phi11 phi12 phi21 phi22 c1 c2 /\
  Vw2_s (sqrt Ndim) phi11 phi12 phi21 phi22 c1 c2 =
    Kcw2_N Ndim phi11 phi12 phi21 phi22 c1 c2.
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         hHat uHat qHat aH aU dH dU dQ aL dLU I sumH
         Ndim phi11 phi12 phi21 phi22 c1 c2 Hpos.
  repeat split.
  - unfold Hstar07. ring.
  - unfold Ustar07. ring.
  - unfold Qstar07. ring.
  - unfold Ucausal07. ring.
  - unfold LHstar07. ring.
  - unfold LQstar07. ring.
  - unfold LUstar07. field; lra.
  - unfold sumQ07. ring.
  - unfold S_pair_reduced07, sumQ07. field; lra.
  - unfold S_pair_reduced07, sumQ07. field; lra.
  - destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat)
      as [Htraj [Hpair HAC]].
    exact Hpair.
  - apply kernel_projection_left.
    + intro Hzero.
      assert (Hsqrtpos : 0 < sqrt Ndim) by (apply sqrt_lt_R0; lra).
      rewrite Hzero in Hsqrtpos.
      lra.
    + apply sqrt_sqrt. lra.
  - apply kernel_projection_right.
    + intro Hzero.
      assert (Hsqrtpos : 0 < sqrt Ndim) by (apply sqrt_lt_R0; lra).
      rewrite Hzero in Hsqrtpos.
      lra.
    + apply sqrt_sqrt. lra.
Qed.
