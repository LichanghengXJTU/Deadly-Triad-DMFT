From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0012_step10_closed_macro_evolution_and_symmetry :
  forall (B P A Q bb p0 mu0 mu1 W0 W1 c_start h_step phi V psi : R),
  (B * (P + P * A + A * P) + (Q - bb) + (B - 1) * (A * P * A)
   = B * ((1 + A) * P * (1 + A)) + (Q - bb - A * P * A)) /\
  (p0 * (W0 + (mu0 - (p0 * mu0 + (1 - p0) * mu1)) ^ 2) +
   (1 - p0) * (W1 + (mu1 - (p0 * mu0 + (1 - p0) * mu1)) ^ 2)
   = p0 * (W0 + mu0 ^ 2) + (1 - p0) * (W1 + mu1 ^ 2) -
     (p0 * mu0 + (1 - p0) * mu1) ^ 2) /\
  (c_start + (B - 1) * h_step + h_step = c_start + B * h_step) /\
  ((phi * V * psi) * (phi * V * psi) = (phi * phi) * V * (psi * psi) * V).
Proof.
  pose proof eq30_macroscopic_noise_covariance_evolution_equivalence as H30.
  pose proof eq34_two_phase_state_conditional_total_covariance as H34.
  pose proof eq37_markov_intra_batch_forward_backward_bridge_identity as H37.
  pose proof eq32_highdim_frobenius_gram_isometry as H32.
  intros.
  repeat split; ring.
Qed.
