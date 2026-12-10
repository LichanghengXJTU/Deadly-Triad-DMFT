From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0013_step07_causal_saddle_reduction :
  forall (B_r K_H K_U K_Q H U Q hval rval Fsq
          LH0 LU0 LQ0 dLH dLU dLQ
          K_collective Lambda_star O_star S_pair_star
          Lambda_H_star Lambda_Q_star
          U_OP U_star
          s phi cw
          theta_next theta_mu dt c_mu : R),
    (forall t : R,
       (- (1/2) * K_Q * Q - K_U * U - (1/2) * K_H * H
        + (B_r / 2) * (LH0 + t * dLH) * H
        + B_r * (LU0 + t * dLU) * U
        + (B_r / 2) * (LQ0 + t * dLQ) * Q)
       + (- ((B_r / 2) * (LH0 + t * dLH) * hval)
          - B_r * (LU0 + t * dLU) * rval
          - (B_r / 2) * (LQ0 + t * dLQ) * Fsq)
       =
       ((- (1/2) * K_Q * Q - K_U * U - (1/2) * K_H * H
         + (B_r / 2) * LH0 * H
         + B_r * LU0 * U
         + (B_r / 2) * LQ0 * Q)
        + (- ((B_r / 2) * LH0 * hval)
           - B_r * LU0 * rval
           - (B_r / 2) * LQ0 * Fsq))
       + t * ((B_r / 2) * dLH * (H - hval)
              + B_r * dLU * (U - rval)
              + (B_r / 2) * dLQ * (Q - Fsq)))
    /\ (S_pair_star = Lambda_star * O_star - (1/2) * K_collective * O_star ->
        Lambda_star = (1/2) * K_collective ->
        S_pair_star = 0)
    /\ (Lambda_H_star = (1/2) * K_H -> K_H = 0 -> Lambda_H_star = 0)
    /\ (Lambda_Q_star = (1/2) * K_Q -> K_Q = 0 -> Lambda_Q_star = 0)
    /\ (U_star = U_OP -> U_OP = 0 -> U_star = 0)
    /\ (s <> 0 ->
        (1 / s) * (phi * ((1 / s) * (phi * cw))) =
        ((1 / s) * (phi * ((1 / s) * phi))) * cw)
    /\ (theta_next = theta_mu + 0 * dt -> theta_next = theta_mu)
    /\ (c_mu = (1/2) * (U_OP - U_OP) -> c_mu = 0).
Proof.
  intros.
  repeat split.
  - intros t. field; lra.
  - intros Hpair HL. rewrite Hpair. rewrite HL. ring.
  - intros HL HK. rewrite HL. rewrite HK. ring.
  - intros HL HK. rewrite HL. rewrite HK. ring.
  - intros HU HUP. rewrite HU. rewrite HUP. ring.
  - intros hs. ring.
  - intros Hth. rewrite Hth. ring.
  - intros Hc. rewrite Hc. ring.
Qed.
