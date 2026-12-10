From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma v0006_macro_update_identity :
  forall (mu bbar : nat -> R) (s : nat),
    (mu s + bbar s) - mu s = bbar s.
Proof.
  intros mu bbar s.
  ring.
Qed.

Lemma v0006_noise_entry_equivalence :
  forall B p pa ap q bb e : R,
    B <> 0 ->
    p + pa + ap + (1 / B) * (q - bb) + ((B - 1) / B) * e
    = (p + pa + ap + e) + (1 / B) * (q - bb - e).
Proof.
  intros B p pa ap q bb e HB.
  replace ((B - 1) / B) with (1 - 1 / B) by (field; lra).
  ring.
Qed.

Lemma v0006_two_phase_total_covariance :
  forall p0 p1 m0 m1 W0 W1 : R,
    p0 + p1 = 1 ->
    p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2)
    + p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
    = p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2)
      - (p0 * m0 + p1 * m1) ^ 2.
Proof.
  intros p0 p1 m0 m1 W0 W1 Hsum.
  replace p1 with (1 - p0) by lra.
  ring.
Qed.

Lemma v0006_markov_bridge_row_sum :
  forall s00 s01 s10 s11 : R,
    s00 + s01 = 1 ->
    s10 + s11 = 1 ->
    (s00 * s00 + s01 * s10) + (s00 * s01 + s01 * s11) = 1.
Proof.
  intros s00 s01 s10 s11 Hs0 Hs1.
  replace s01 with (1 - s00) by lra.
  replace s11 with (1 - s10) by lra.
  ring.
Qed.

Lemma v0006_frobenius_rank_one_isometry :
  forall ph1 ph2 ps1 ps2 v : R,
    (ph1 * v * ps1) ^ 2 + (ph1 * v * ps2) ^ 2
    + (ph2 * v * ps1) ^ 2 + (ph2 * v * ps2) ^ 2
    = (ph1 ^ 2 + ph2 ^ 2) * v ^ 2 * (ps1 ^ 2 + ps2 ^ 2).
Proof.
  intros ph1 ph2 ps1 ps2 v.
  ring.
Qed.

Lemma v0006_noise_symmetry_2x2 :
  forall B c11 c12 c21 c22 p11 p12 p22 q12 bb12 : R,
    B <> 0 ->
    (c11 * p11 + c12 * p12) * c21
    + (c11 * p12 + c12 * p22) * c22
    + (1 / B) * (q12 - bb12)
    = (c21 * p11 + c22 * p12) * c11
      + (c21 * p12 + c22 * p22) * c12
      + (1 / B) * (q12 - bb12).
Proof.
  intros B c11 c12 c21 c22 p11 p12 p22 q12 bb12 HB.
  ring.
Qed.

Lemma v0006_online_B1_reduction :
  forall B p pa ap q bb e : R,
    B = 1 ->
    (p + pa + ap + e) + (1 / B) * (q - bb - e) = p + pa + ap + q - bb.
Proof.
  intros B p pa ap q bb e HB.
  replace B with 1 by lra.
  replace (1 / 1) with 1 by (field; lra).
  ring.
Qed.

Theorem v0006_step10_closed_macro_evolution_and_symmetry :
  forall (mu bbar : nat -> R) (s : nat)
         (B p pa ap q bb e : R)
         (p0 p1 m0 m1 W0 W1 : R)
         (s00 s01 s10 s11 : R)
         (ph1 ph2 ps1 ps2 v : R)
         (c11 c12 c21 c22 p11 p12 p22 q12 bb12 : R),
    B <> 0 ->
    p0 + p1 = 1 ->
    s00 + s01 = 1 ->
    s10 + s11 = 1 ->
    B = 1 ->
    ((mu s + bbar s) - mu s = bbar s)
    /\ (p + pa + ap + (1 / B) * (q - bb) + ((B - 1) / B) * e
        = (p + pa + ap + e) + (1 / B) * (q - bb - e))
    /\ (p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2)
        + p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
        = p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2)
          - (p0 * m0 + p1 * m1) ^ 2)
    /\ ((s00 * s00 + s01 * s10) + (s00 * s01 + s01 * s11) = 1)
    /\ ((ph1 * v * ps1) ^ 2 + (ph1 * v * ps2) ^ 2
        + (ph2 * v * ps1) ^ 2 + (ph2 * v * ps2) ^ 2
        = (ph1 ^ 2 + ph2 ^ 2) * v ^ 2 * (ps1 ^ 2 + ps2 ^ 2))
    /\ ((c11 * p11 + c12 * p12) * c21
        + (c11 * p12 + c12 * p22) * c22
        + (1 / B) * (q12 - bb12)
        = (c21 * p11 + c22 * p12) * c11
          + (c21 * p12 + c22 * p22) * c12
          + (1 / B) * (q12 - bb12))
    /\ ((p + pa + ap + e) + (1 / B) * (q - bb - e)
        = p + pa + ap + q - bb).
Proof.
  intros mu bbar s B p pa ap q bb e p0 p1 m0 m1 W0 W1
         s00 s01 s10 s11 ph1 ph2 ps1 ps2 v
         c11 c12 c21 c22 p11 p12 p22 q12 bb12
         HB Hsum Hs0 Hs1 HB1.
  repeat split.
  - exact (v0006_macro_update_identity mu bbar s).
  - exact (v0006_noise_entry_equivalence B p pa ap q bb e HB).
  - exact (v0006_two_phase_total_covariance p0 p1 m0 m1 W0 W1 Hsum).
  - exact (v0006_markov_bridge_row_sum s00 s01 s10 s11 Hs0 Hs1).
  - exact (v0006_frobenius_rank_one_isometry ph1 ph2 ps1 ps2 v).
  - exact (v0006_noise_symmetry_2x2 B c11 c12 c21 c22 p11 p12 p22 q12 bb12 HB).
  - exact (v0006_online_B1_reduction B p pa ap q bb e HB1).
Qed.
