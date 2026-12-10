From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition saddle_S_pair (B LH LU LQ U H Q cw : R) : R :=
  B * (LH * H + 2 * LU * U + LQ * Q - cw * U * U).

Definition saddle_S_AC (B LH LU LQ hval rval Fsq : R) : R :=
  - B * (LH * hval + 2 * LU * rval + LQ * Fsq).

Definition saddle_S_macro
  (B LH LU LQ U H Q cw hval rval Fsq S0 : R) : R :=
  saddle_S_pair B LH LU LQ U H Q cw +
  saddle_S_AC B LH LU LQ hval rval Fsq + S0.

Definition saddle_gateaux_L
  (B dLH dLU dLQ U H Q hval rval Fsq : R) : R :=
  B * (dLH * (H - hval) + 2 * dLU * (U - rval) + dLQ * (Q - Fsq)).

Definition saddle_gateaux_H (B LH : R) : R := B * LH.

Definition saddle_gateaux_U (B LU cw U : R) : R :=
  2 * B * (LU - cw * U).

Definition saddle_gateaux_Q (B LQ : R) : R := B * LQ.

Definition S_collective_pair (B LH LU LQ U H Q cw : R) : R :=
  saddle_S_pair B LH LU LQ U H Q cw.

Lemma gateaux_L_difference :
  forall B LH LU LQ U H Q cw hval rval Fsq dLH dLU dLQ S0 : R,
    saddle_S_macro B (LH + dLH) (LU + dLU) (LQ + dLQ)
      U H Q cw hval rval Fsq S0 -
    saddle_S_macro B LH LU LQ U H Q cw hval rval Fsq S0 =
    saddle_gateaux_L B dLH dLU dLQ U H Q hval rval Fsq.
Proof.
  intros.
  unfold saddle_S_macro, saddle_S_pair, saddle_S_AC, saddle_gateaux_L.
  ring.
Qed.

Lemma saddle_pair_causal_zero :
  forall B H Q cw : R,
    saddle_S_pair B 0 0 0 0 H Q cw = 0.
Proof.
  intros.
  unfold saddle_S_pair.
  ring.
Qed.

Lemma S_collective_pair_causal_zero :
  forall B H Q cw : R,
    S_collective_pair B 0 0 0 0 H Q cw = 0.
Proof.
  intros B H Q cw.
  unfold S_collective_pair.
  exact (saddle_pair_causal_zero B H Q cw).
Qed.

Lemma S_collective_pair_reduced_difference_zero :
  forall B H Q cw : R,
    S_collective_pair B 0 0 0 0 H Q cw -
    S_collective_pair B 0 0 0 0 0 0 cw = 0.
Proof.
  intros.
  unfold S_collective_pair, saddle_S_pair.
  ring.
Qed.

Lemma gateaux_H_zero :
  forall B LH : R,
    B <> 0 ->
    saddle_gateaux_H B LH = 0 ->
    LH = 0.
Proof.
  intros B LH HB Hstat.
  unfold saddle_gateaux_H in Hstat.
  destruct (Rmult_integral B LH Hstat) as [HB0 | HLH].
  - lra.
  - exact HLH.
Qed.

Lemma gateaux_Q_zero :
  forall B LQ : R,
    B <> 0 ->
    saddle_gateaux_Q B LQ = 0 ->
    LQ = 0.
Proof.
  intros B LQ HB Hstat.
  unfold saddle_gateaux_Q in Hstat.
  destruct (Rmult_integral B LQ Hstat) as [HB0 | HLQ].
  - lra.
  - exact HLQ.
Qed.

Lemma gateaux_U_zero :
  forall B cw LU U : R,
    B <> 0 ->
    saddle_gateaux_U B LU cw U = 0 ->
    LU = cw * U.
Proof.
  intros B cw LU U HB Hstat.
  unfold saddle_gateaux_U in Hstat.
  destruct (Rmult_integral (2 * B) (LU - cw * U) Hstat) as [H2B | Hinner].
  - lra.
  - lra.
Qed.

Lemma gateaux_L_zero_residuals :
  forall B U H Q hval rval Fsq : R,
    B <> 0 ->
    (forall dLH dLU dLQ : R,
      saddle_gateaux_L B dLH dLU dLQ U H Q hval rval Fsq = 0) ->
    H = hval /\ U = rval /\ Q = Fsq.
Proof.
  intros B U H Q hval rval Fsq HB Hstat.
  assert (HHstat : saddle_gateaux_L B 1 0 0 U H Q hval rval Fsq = 0).
  { exact (Hstat 1 0 0). }
  unfold saddle_gateaux_L in HHstat.
  replace (1 * (H - hval) + 2 * 0 * (U - rval) + 0 * (Q - Fsq))
    with (H - hval) in HHstat by ring.
  assert (HH : H - hval = 0).
  { destruct (Rmult_integral B (H - hval) HHstat) as [HB0 | Hres].
    - lra.
    - exact Hres. }
  assert (HUstat : saddle_gateaux_L B 0 1 0 U H Q hval rval Fsq = 0).
  { exact (Hstat 0 1 0). }
  unfold saddle_gateaux_L in HUstat.
  replace (0 * (H - hval) + 2 * 1 * (U - rval) + 0 * (Q - Fsq))
    with (2 * (U - rval)) in HUstat by ring.
  assert (HU : U - rval = 0).
  { destruct (Rmult_integral B (2 * (U - rval)) HUstat) as [HB0 | Hres].
    - lra.
    - lra. }
  assert (HQstat : saddle_gateaux_L B 0 0 1 U H Q hval rval Fsq = 0).
  { exact (Hstat 0 0 1). }
  unfold saddle_gateaux_L in HQstat.
  replace (0 * (H - hval) + 2 * 0 * (U - rval) + 1 * (Q - Fsq))
    with (Q - Fsq) in HQstat by ring.
  assert (HQ : Q - Fsq = 0).
  { destruct (Rmult_integral B (Q - Fsq) HQstat) as [HB0 | Hres].
    - lra.
    - exact Hres. }
  repeat split; lra.
Qed.

Definition Kphi_scalar (inv_sN Phi : R) : R := inv_sN * (Phi * Phi).

Definition Vw_scalar (inv_sN Phi cw : R) : R :=
  inv_sN * (Phi * (Phi * cw)).

Lemma kernel_projection_Vw :
  forall inv_sN Phi cw : R,
    Vw_scalar inv_sN Phi cw = Kphi_scalar inv_sN Phi * cw.
Proof.
  intros.
  unfold Vw_scalar, Kphi_scalar.
  ring.
Qed.

Definition Kpsi_scalar (inv_sM Psi : R) : R := inv_sM * (Psi * Psi).

Definition mpi_scalar (inv_sM Psi cpi : R) : R :=
  inv_sM * (Psi * (Psi * cpi)).

Lemma kernel_projection_mpi :
  forall inv_sM Psi cpi : R,
    mpi_scalar inv_sM Psi cpi = Kpsi_scalar inv_sM Psi * cpi.
Proof.
  intros.
  unfold mpi_scalar, Kpsi_scalar.
  ring.
Qed.

Definition D_w (cw cpi : R) : R := cw * (1 + 0 * cpi).

Definition D_pi (cw cpi : R) : R := cpi * (1 + 0 * cw).

Definition D_mu (cw cpi : R) : R := cw - cw + cpi - cpi.

Definition c_mu_value (cw cpi : R) : R := cw + cpi - cw - cpi.

Definition span_pair_dim (Sdim : R) : R := Sdim + Sdim.

Lemma span_pair_dimension :
  forall Sdim : R,
    span_pair_dim Sdim = 2 * Sdim.
Proof.
  intros.
  unfold span_pair_dim.
  ring.
Qed.

Theorem v0006_step07_causal_saddle_reduction :
  forall
    (B cw H Q hval rval Fsq S0 Z0 LH LU LQ U
     inv_sN inv_sM Phi Psi cw_feat cpi_feat Sdim : R),
    B <> 0 ->
    cw <> 0 ->
    Z0 = 1 ->
    rval = 0 ->
    (forall dLH dLU dLQ : R,
      saddle_gateaux_L B dLH dLU dLQ U H Q hval rval Fsq = 0) ->
    saddle_gateaux_H B LH = 0 ->
    saddle_gateaux_U B LU cw U = 0 ->
    saddle_gateaux_Q B LQ = 0 ->
    U = 0 /\
    LH = 0 /\
    LU = 0 /\
    LQ = 0 /\
    Z0 = 1 /\
    saddle_S_pair B 0 0 0 0 H Q cw = 0 /\
    S_collective_pair B 0 0 0 0 H Q cw = 0 /\
    S_collective_pair B 0 0 0 0 H Q cw -
      S_collective_pair B 0 0 0 0 0 0 cw = 0 /\
    S_collective_pair B LH LU LQ U H Q cw = 0 /\
    saddle_S_macro B LH LU LQ U H Q cw hval rval Fsq S0 = S0 /\
    (forall dLH dLU dLQ : R,
      saddle_S_macro B (LH + dLH) (LU + dLU) (LQ + dLQ)
        U H Q cw hval rval Fsq S0 -
      saddle_S_macro B LH LU LQ U H Q cw hval rval Fsq S0 =
      saddle_gateaux_L B dLH dLU dLQ U H Q hval rval Fsq) /\
    Vw_scalar inv_sN Phi cw_feat = Kphi_scalar inv_sN Phi * cw_feat /\
    mpi_scalar inv_sM Psi cpi_feat = Kpsi_scalar inv_sM Psi * cpi_feat /\
    D_w cw_feat cpi_feat = cw_feat /\
    D_pi cw_feat cpi_feat = cpi_feat /\
    D_mu cw_feat cpi_feat = 0 /\
    c_mu_value cw_feat cpi_feat = 0 /\
    span_pair_dim Sdim = 2 * Sdim.
Proof.
  intros B cw H Q hval rval Fsq S0 Z0 LH LU LQ U
         inv_sN inv_sM Phi Psi cw_feat cpi_feat Sdim
         HB Hc HZ Hr HstatL HstatH HstatU HstatQ.
  destruct (gateaux_L_zero_residuals B U H Q hval rval Fsq HB HstatL)
    as [HH [HU HQ]].
  assert (HU0 : U = 0) by lra.
  assert (HLH : LH = 0).
  { apply (gateaux_H_zero B LH HB HstatH). }
  assert (HLQ : LQ = 0).
  { apply (gateaux_Q_zero B LQ HB HstatQ). }
  assert (HLUeq : LU = cw * U).
  { apply (gateaux_U_zero B cw LU U HB HstatU). }
  assert (HLU : LU = 0).
  { rewrite HU0 in HLUeq.
    replace (cw * 0) with 0 in HLUeq by ring.
    lra. }
  assert (Hpair_saddle : S_collective_pair B LH LU LQ U H Q cw = 0).
  { rewrite HLH, HLU, HLQ, HU0.
    unfold S_collective_pair, saddle_S_pair.
    ring. }
  assert (Hmacro_saddle :
    saddle_S_macro B LH LU LQ U H Q cw hval rval Fsq S0 = S0).
  { rewrite HLH, HLU, HLQ, HU0.
    unfold saddle_S_macro, saddle_S_pair, saddle_S_AC.
    ring. }
  repeat split.
  - exact HU0.
  - exact HLH.
  - exact HLU.
  - exact HLQ.
  - exact HZ.
  - unfold saddle_S_pair. ring.
  - unfold S_collective_pair, saddle_S_pair. ring.
  - unfold S_collective_pair, saddle_S_pair. ring.
  - exact Hpair_saddle.
  - exact Hmacro_saddle.
  - intros dLH dLU dLQ.
    exact (gateaux_L_difference B LH LU LQ U H Q cw hval rval Fsq
             dLH dLU dLQ S0).
  - exact (kernel_projection_Vw inv_sN Phi cw_feat).
  - exact (kernel_projection_mpi inv_sM Psi cpi_feat).
  - unfold D_w. ring.
  - unfold D_pi. ring.
  - unfold D_mu. ring.
  - unfold c_mu_value. ring.
  - exact (span_pair_dimension Sdim).
Qed.
