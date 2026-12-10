From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition v0015_step07_S_collective_pair (S_kin J : R) : R :=
  S_kin - (1 / 2) * J * J.

Definition v0015_step07_Kphi (kN Phi : R) : R :=
  kN * (Phi * Phi).

Definition v0015_step07_Kpsi (kM Psi : R) : R :=
  kM * (Psi * Psi).

Definition v0015_step07_Vw (kN Phi cw : R) : R :=
  kN * Phi * (Phi * cw).

Definition v0015_step07_mpi (kM Psi cpi : R) : R :=
  kM * Psi * (Psi * cpi).

Definition v0015_step07_eta (Psi ceta : R) : R :=
  Psi * (ceta + 0).

Definition v0015_step07_feta (kM Psi ceta : R) : R :=
  1 + v0015_step07_Kpsi kM Psi * ceta.

Definition v0015_step07_Vweta (kN kM Phi Psi Cweta : R) : R :=
  v0015_step07_Kphi kN Phi * Cweta * v0015_step07_Kpsi kM Psi.

Definition v0015_step07_Vetaeta (kM Psi Cetaeta : R) : R :=
  v0015_step07_Kpsi kM Psi * Cetaeta * v0015_step07_Kpsi kM Psi.

Lemma v0015_step07_sum9_squares_zero :
  forall a b c d e f g h i : R,
    a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h + i * i = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0.
Proof.
  intros a b c d e f g h i H.
  repeat split; nra.
Qed.

Theorem v0015_step07_causal_saddle_reduction :
  forall (N M kN kM B_r LH LQ Uw Upi Umu Ueta
          theta_mu_n theta_mu_n1 Phi Psi cw cpi ceta
          Cweta Cetaeta J S_kin Z0 : R),
    N <> 0 ->
    M <> 0 ->
    kN = 1 / N ->
    kM = 1 / M ->
    (LH * LH + LQ * LQ + Uw * Uw + Upi * Upi + Umu * Umu + Ueta * Ueta +
     (theta_mu_n1 - theta_mu_n) * (theta_mu_n1 - theta_mu_n) +
     v0015_step07_S_collective_pair S_kin J * v0015_step07_S_collective_pair S_kin J +
     (Z0 - 1) * (Z0 - 1) = 0) ->
    LH = 0 /\ LQ = 0 /\ Uw = 0 /\ Upi = 0 /\ Umu = 0 /\ Ueta = 0 /\
    theta_mu_n1 = theta_mu_n /\
    v0015_step07_S_collective_pair S_kin J = 0 /\ Z0 = 1 /\
    v0015_step07_Vw kN Phi cw = (1 / N) * (Phi * Phi) * cw /\
    v0015_step07_mpi kM Psi cpi = (1 / M) * (Psi * Psi) * cpi /\
    v0015_step07_eta Psi ceta = Psi * ceta /\
    v0015_step07_feta kM Psi ceta = 1 + (1 / M) * (Psi * Psi) * ceta /\
    v0015_step07_Vweta kN kM Phi Psi Cweta =
      (1 / N) * (Phi * Phi) * Cweta * ((1 / M) * (Psi * Psi)) /\
    v0015_step07_Vetaeta kM Psi Cetaeta =
      ((1 / M) * (Psi * Psi)) * Cetaeta * ((1 / M) * (Psi * Psi)) /\
    v0015_step07_Kphi kN Phi = (1 / N) * (Phi * Phi) /\
    v0015_step07_Kpsi kM Psi = (1 / M) * (Psi * Psi).
Proof.
  intros N M kN kM B_r LH LQ Uw Upi Umu Ueta
         theta_mu_n theta_mu_n1 Phi Psi cw cpi ceta
         Cweta Cetaeta J S_kin Z0 HN HM HkN HkM Hstat.
  assert (Hzero :
    LH = 0 /\ LQ = 0 /\ Uw = 0 /\ Upi = 0 /\ Umu = 0 /\ Ueta = 0 /\
    (theta_mu_n1 - theta_mu_n) = 0 /\
    v0015_step07_S_collective_pair S_kin J = 0 /\
    (Z0 - 1) = 0).
  { apply (v0015_step07_sum9_squares_zero LH LQ Uw Upi Umu Ueta
      (theta_mu_n1 - theta_mu_n)
      (v0015_step07_S_collective_pair S_kin J)
      (Z0 - 1)).
    exact Hstat. }
  destruct Hzero as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  repeat split.
  - exact H1.
  - exact H2.
  - exact H3.
  - exact H4.
  - exact H5.
  - exact H6.
  - lra.
  - exact H8.
  - lra.
  - unfold v0015_step07_Vw. rewrite HkN. ring.
  - unfold v0015_step07_mpi. rewrite HkM. ring.
  - unfold v0015_step07_eta. ring.
  - unfold v0015_step07_feta, v0015_step07_Kpsi. rewrite HkM. ring.
  - unfold v0015_step07_Vweta, v0015_step07_Kphi, v0015_step07_Kpsi.
    rewrite HkN. rewrite HkM. ring.
  - unfold v0015_step07_Vetaeta, v0015_step07_Kpsi. rewrite HkM. ring.
  - unfold v0015_step07_Kphi. rewrite HkN. reflexivity.
  - unfold v0015_step07_Kpsi. rewrite HkM. reflexivity.
Qed.
