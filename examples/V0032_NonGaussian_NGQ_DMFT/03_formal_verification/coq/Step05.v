From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0032_ngq_step05_trace_Q_parameters :
  forall (B : nat) (invB : R) (F rho Delta Rr sig_pi2 ka : nat -> R),
    (forall b, (b < B)%nat -> sig_pi2 b <> 0) ->
    (forall b, (b < B)%nat -> ka b = 1) ->
    invB * sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)
      = invB * sumN B (fun b => (F b * rho b * Delta b) * (F b * rho b * Delta b))
    /\ invB * sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rr b) ^ 2 / (sig_pi2 b) ^ 2)
      = invB * sumN B (fun b => (ka b * rho b * Delta b * Rr b / sig_pi2 b) * (ka b * rho b * Delta b * Rr b / sig_pi2 b))
    /\ invB * sumN B (fun b => F b * ka b * (rho b) ^ 2 * (Delta b) ^ 2 * Rr b / sig_pi2 b)
      = invB * sumN B (fun b => (F b * rho b * Delta b) * (ka b * rho b * Delta b * Rr b / sig_pi2 b))
    /\ invB * sumN B (fun b => (F b * rho b * Delta b) * (ka b * rho b * Delta b * Rr b / sig_pi2 b))
      = invB * sumN B (fun b => (ka b * rho b * Delta b * Rr b / sig_pi2 b) * (F b * rho b * Delta b))
    /\ invB * sumN B (fun b => (ka b * rho b * Delta b * Rr b / sig_pi2 b) * (ka b * rho b * Delta b * Rr b / sig_pi2 b))
      = invB * sumN B (fun b => (rho b * Delta b * Rr b / sig_pi2 b) * (rho b * Delta b * Rr b / sig_pi2 b))
    /\ invB * sumN B (fun b => F b * ka b * (rho b) ^ 2 * (Delta b) ^ 2 * Rr b / sig_pi2 b)
      = invB * sumN B (fun b => F b * (rho b) ^ 2 * (Delta b) ^ 2 * Rr b / sig_pi2 b).
Proof.
  intros B invB F rho Delta Rr sig_pi2 ka Hs Hka.
  repeat split.
  - assert (Hsum1 :
        sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)
        = sumN B (fun b => (F b * rho b * Delta b) * (F b * rho b * Delta b))).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hsum1. reflexivity.
  - assert (Hsum2 :
        sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rr b) ^ 2 / (sig_pi2 b) ^ 2)
        = sumN B (fun b => (ka b * rho b * Delta b * Rr b / sig_pi2 b) * (ka b * rho b * Delta b * Rr b / sig_pi2 b))).
    { apply sumN_ext. intros b Hb.
      assert (Hs_b : sig_pi2 b <> 0) by (apply Hs; exact Hb).
      field; repeat split; try exact Hs_b; try (apply pow_nonzero; exact Hs_b); try lra; try nra. }
    rewrite Hsum2. reflexivity.
  - assert (Hsum3 :
        sumN B (fun b => F b * ka b * (rho b) ^ 2 * (Delta b) ^ 2 * Rr b / sig_pi2 b)
        = sumN B (fun b => (F b * rho b * Delta b) * (ka b * rho b * Delta b * Rr b / sig_pi2 b))).
    { apply sumN_ext. intros b Hb.
      assert (Hs_b : sig_pi2 b <> 0) by (apply Hs; exact Hb).
      field; repeat split; try exact Hs_b; try (apply pow_nonzero; exact Hs_b); try lra; try nra. }
    rewrite Hsum3. reflexivity.
  - assert (Hsum4 :
        sumN B (fun b => (F b * rho b * Delta b) * (ka b * rho b * Delta b * Rr b / sig_pi2 b))
        = sumN B (fun b => (ka b * rho b * Delta b * Rr b / sig_pi2 b) * (F b * rho b * Delta b))).
    { apply sumN_ext. intros b Hb. apply Rmult_comm. }
    rewrite Hsum4. reflexivity.
  - assert (Hsum5 :
        sumN B (fun b => (ka b * rho b * Delta b * Rr b / sig_pi2 b) * (ka b * rho b * Delta b * Rr b / sig_pi2 b))
        = sumN B (fun b => (rho b * Delta b * Rr b / sig_pi2 b) * (rho b * Delta b * Rr b / sig_pi2 b))).
    { apply sumN_ext. intros b Hb.
      assert (Hka_b : ka b = 1) by (apply Hka; exact Hb).
      rewrite Hka_b.
      assert (Hnum : 1 * rho b * Delta b * Rr b = rho b * Delta b * Rr b) by ring.
      rewrite Hnum. reflexivity. }
    rewrite Hsum5. reflexivity.
  - assert (Hsum6 :
        sumN B (fun b => F b * ka b * (rho b) ^ 2 * (Delta b) ^ 2 * Rr b / sig_pi2 b)
        = sumN B (fun b => F b * (rho b) ^ 2 * (Delta b) ^ 2 * Rr b / sig_pi2 b)).
    { apply sumN_ext. intros b Hb.
      assert (Hka_b : ka b = 1) by (apply Hka; exact Hb).
      rewrite Hka_b.
      assert (Hnum : F b * 1 * (rho b) ^ 2 * (Delta b) ^ 2 * Rr b
                     = F b * (rho b) ^ 2 * (Delta b) ^ 2 * Rr b) by ring.
      rewrite Hnum. reflexivity. }
    rewrite Hsum6. reflexivity.
Qed.
