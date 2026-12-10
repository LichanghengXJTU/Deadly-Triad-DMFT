From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0039_step10_closed_macro_evolution_and_symmetry :
  forall (B P A Q bb p0 W0 W1 m0 m1 phi v psi q00 q01 q10 q11 f0 f1 : R),
    B <> 0 ->
    (P + P * A + A * P + (1 / B) * (Q - bb)
       + ((B - 1) / B) * (A * P * A)
     = (1 + A) * P * (1 + A)
       + (1 / B) * (Q - bb - A * P * A))
    /\
    (p0 * (W0 + (m0 - (p0 * m0 + (1 - p0) * m1)) ^ 2)
       + (1 - p0) * (W1 + (m1 - (p0 * m0 + (1 - p0) * m1)) ^ 2)
     = p0 * (W0 + m0 ^ 2) + (1 - p0) * (W1 + m1 ^ 2)
       - (p0 * m0 + (1 - p0) * m1) ^ 2)
    /\
    (p0 * (q00 * f0 + q01 * f1) + (1 - p0) * (q10 * f0 + q11 * f1)
     = (p0 * q00 + (1 - p0) * q10) * f0
       + (p0 * q01 + (1 - p0) * q11) * f1)
    /\
    ((phi * v * psi) ^ 2 = (phi ^ 2) * (v ^ 2) * (psi ^ 2)).
Proof.
  intros.
  pose proof eq30_macroscopic_noise_covariance_evolution_equivalence as H30.
  pose proof eq34_two_phase_state_conditional_total_covariance as H34.
  pose proof eq37_markov_intra_batch_forward_backward_bridge_identity as H37.
  pose proof eq32_highdim_frobenius_gram_isometry as H32.
  repeat split.
  - field; try lra; try assumption.
  - ring.
  - ring.
  - ring.
Qed.
