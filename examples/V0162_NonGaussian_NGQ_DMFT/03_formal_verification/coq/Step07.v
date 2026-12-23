From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_matvec (B : nat) (K : Mat) (c : nat -> R) : nat -> R :=
  fun b => sumN B (fun b' => K b b' * c b').

Definition step07_in_span (B : nat) (K : Mat) (v : nat -> R) : Prop :=
  exists c : nat -> R,
    forall b, v b = sumN B (fun b' => K b b' * c b').

Lemma step07_sum_comm_matvec :
  forall (B : nat) (K : Mat) (c : nat -> R),
    sumN B (fun b => step07_matvec B K c b)
    = sumN B (fun b' => c b' * sumN B (fun b => K b b')).
Proof.
  intros B K c.
  unfold step07_matvec.
  rewrite (sumN_comm B B (fun b b' => K b b' * c b')).
  apply sumN_ext.
  intros b' Hb'.
  rewrite sumN_scale_r.
  ring.
Qed.

Theorem v0162_ngq_step07_kernel_span_projection :
  forall (N M B : nat) (invN invM : R) (Phi Psi : Mat)
         (cw cpi cmu mu0 : nat -> R) (eta_mu : R) (n : nat),
    (sumN B (fun b => step07_matvec B (gram_from_Phi N invN Phi) cw b)
      = sumN B (fun b' => cw b' * sumN B (fun b => gram_from_Phi N invN Phi b b')))
    /\
    (sumN B (fun b => step07_matvec B (gram_from_Phi M invM Psi) cpi b)
      = sumN B (fun b' => cpi b' * sumN B (fun b => gram_from_Phi M invM Psi b b')))
    /\
    (sumN B (fun b => step07_matvec B (gram_from_Phi M invM Psi) cmu b)
      = sumN B (fun b' => cmu b' * sumN B (fun b => gram_from_Phi M invM Psi b b')))
    /\
    (sumN B (fun b => (1 - eta_mu) ^ n * mu0 b
                     + step07_matvec B (gram_from_Phi M invM Psi) cmu b)
      = (1 - eta_mu) ^ n * sumN B mu0
        + sumN B (fun b' => cmu b' * sumN B (fun b => gram_from_Phi M invM Psi b b')))
    /\
    step07_in_span B (gram_from_Phi N invN Phi)
      (step07_matvec B (gram_from_Phi N invN Phi) cw)
    /\
    step07_in_span B (gram_from_Phi M invM Psi)
      (step07_matvec B (gram_from_Phi M invM Psi) cpi)
    /\
    step07_in_span B (gram_from_Phi M invM Psi)
      (step07_matvec B (gram_from_Phi M invM Psi) cmu).
Proof.
  intros N M B invN invM Phi Psi cw cpi cmu mu0 eta_mu n.
  repeat match goal with |- ?A /\ ?B => split end.
  - apply step07_sum_comm_matvec.
  - apply step07_sum_comm_matvec.
  - apply step07_sum_comm_matvec.
  - rewrite sumN_plus, sumN_scale_l.
    rewrite step07_sum_comm_matvec.
    reflexivity.
  - unfold step07_in_span.
    exists cw.
    intros b.
    unfold step07_matvec.
    reflexivity.
  - unfold step07_in_span.
    exists cpi.
    intros b.
    unfold step07_matvec.
    reflexivity.
  - unfold step07_in_span.
    exists cmu.
    intros b.
    unfold step07_matvec.
    reflexivity.
Qed.
