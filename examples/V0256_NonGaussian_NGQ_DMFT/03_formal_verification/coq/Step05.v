From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_mul (k v : nat -> R) : nat -> R := fun b => k b * v b.

Definition Step05_dw (rho Del : nat -> R) : nat -> R :=
  fun b => rho b * Del b.

Definition Step05_dpi (sigpi2 : R) (rho Del Rfac : nat -> R) : nat -> R :=
  fun b => rho b * Del b * Rfac b / sigpi2.

Definition Step05_quad_charge
    (B : nat) (K : nat -> nat -> R) (c : nat -> R) : R :=
  sumN B (fun b => c b * sumN B (fun j => K b j * c j)).

Definition Step05_quad_factor
    (B : nat) (K : nat -> nat -> R) (k v : nat -> R) : R :=
  sumN B (fun b => sumN B (fun j => K b j * (k b * k j * v b * v j))).

Definition Step05_cross_charge
    (B : nat) (K : nat -> nat -> R) (u v : nat -> R) : R :=
  sumN B (fun b => u b * sumN B (fun j => K b j * v j))
  + sumN B (fun b => v b * sumN B (fun j => K b j * u j)).

Definition Step05_cross_factor
    (B : nat) (K : nat -> nat -> R)
    (ku kv u v : nat -> R) : R :=
  sumN B
    (fun b =>
       sumN B
         (fun j =>
            K b j *
              (ku b * kv j * u b * v j
               + kv b * ku j * v b * u j))).

Lemma Step05_quad_factorization :
  forall (B : nat) (K : nat -> nat -> R) (k v : nat -> R),
    Step05_quad_charge B K (Step05_mul k v) =
    Step05_quad_factor B K k v.
Proof.
  intros B K k v.
  unfold Step05_quad_charge, Step05_quad_factor, Step05_mul.
  apply sumN_ext.
  intros b Hb.
  rewrite <- (sumN_scale_l B (k b * v b)
                (fun j => K b j * (k j * v j))).
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma Step05_cross_factorization :
  forall (B : nat) (K : nat -> nat -> R)
         (ku kv u v : nat -> R),
    Step05_cross_charge B K (Step05_mul ku u) (Step05_mul kv v) =
    Step05_cross_factor B K ku kv u v.
Proof.
  intros B K ku kv u v.
  unfold Step05_cross_charge, Step05_cross_factor, Step05_mul.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros b Hb.
  rewrite <- (sumN_scale_l B (ku b * u b)
                (fun j => K b j * (kv j * v j))).
  rewrite <- (sumN_scale_l B (kv b * v b)
                (fun j => K b j * (ku j * u j))).
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Theorem v0256_ngq_step05_trace_Q_parameters :
  forall (B : nat) (K : nat -> nat -> R)
         (rho Del Rfac kc ka : nat -> R)
         (sigpi2 etaW etaPi B_r : R),
    (etaW ^ 2 / B_r ^ 2) *
      Step05_quad_charge B K
        (Step05_mul kc (Step05_dw rho Del))
    + (etaPi ^ 2 / B_r ^ 2) *
      Step05_quad_charge B K
        (Step05_mul ka (Step05_dpi sigpi2 rho Del Rfac))
    + (etaW * etaPi / (2 * B_r ^ 2)) *
      Step05_cross_charge B K
        (Step05_mul kc (Step05_dw rho Del))
        (Step05_mul ka (Step05_dpi sigpi2 rho Del Rfac))
    =
    (etaW ^ 2 / B_r ^ 2) *
      Step05_quad_factor B K kc (Step05_dw rho Del)
    + (etaPi ^ 2 / B_r ^ 2) *
      Step05_quad_factor B K ka (Step05_dpi sigpi2 rho Del Rfac)
    + (etaW * etaPi / (2 * B_r ^ 2)) *
      Step05_cross_factor B K kc ka
        (Step05_dw rho Del)
        (Step05_dpi sigpi2 rho Del Rfac).
Proof.
  intros B K rho Del Rfac kc ka sigpi2 etaW etaPi B_r.
  rewrite (Step05_quad_factorization B K kc (Step05_dw rho Del)).
  rewrite (Step05_quad_factorization B K ka
             (Step05_dpi sigpi2 rho Del Rfac)).
  rewrite (Step05_cross_factorization B K kc ka
             (Step05_dw rho Del)
             (Step05_dpi sigpi2 rho Del Rfac)).
  reflexivity.
Qed.
