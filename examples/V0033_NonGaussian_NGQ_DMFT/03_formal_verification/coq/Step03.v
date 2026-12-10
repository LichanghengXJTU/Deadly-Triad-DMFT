From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Record V0033Step03Data := mkV0033Step03Data {
  vn : nat;
  vb : nat;
  vJw : nat -> R;
  vJpi : nat -> R;
  vJmu : nat -> R;
  vW : nat -> R;
  vThetaPi : nat -> R;
  vThetaMu : nat -> R;
  vWHat : nat -> R;
  vThetaPiHat : nat -> R;
  vThetaMuHat : nat -> R;
  vGamma : R;
  vInvSqrtN : R;
  vEtaWOverBsqrtN : R;
  vEtaPiOverBsqrtM : R;
  vInvSigPi2 : R;
  vF : nat -> nat -> R;
  vFnext : nat -> nat -> R;
  vIS : nat -> nat -> R;
  vRho : nat -> nat -> R;
  vFhat : nat -> nat -> R;
  vDelta : nat -> nat -> R;
  vDeltaHat : nat -> nat -> R;
  vReward : nat -> nat -> R;
  vTau : nat -> nat -> R;
  vTauHat : nat -> nat -> R;
  vMPi : nat -> nat -> R;
  vMMu : nat -> nat -> R;
  vK0 : nat -> nat -> R;
  vRact : nat -> nat -> R;
  vPhiS : nat -> nat -> R;
  vPhiNext : nat -> nat -> R;
  vPsiS : nat -> nat -> R
}.

Definition vSourceTerm (D : V0033Step03Data) (n : nat) : R :=
  vJw D n * vW D n + vJpi D n * vThetaPi D n + vJmu D n * vThetaMu D n.

Definition vParTerm (D : V0033Step03Data) (n : nat) : R :=
  vWHat D n * (vW D (S n) - vW D n) +
  vThetaPiHat D n * (vThetaPi D (S n) - vThetaPi D n) +
  vThetaMuHat D n * (vThetaMu D (S n) - vThetaMu D n).

Definition vFCons (D : V0033Step03Data) (n b : nat) : R :=
  vFhat D n b *
    (vFnext D n b - vIS D n b - vGamma D * vRho D n b * vF D n b).

Definition vDeltaCons (D : V0033Step03Data) (n b : nat) : R :=
  vDeltaHat D n b *
    (vDelta D n b - vReward D n b
     - (vGamma D * (vW D n * vPhiNext D n b) * vInvSqrtN D)
     + ((vW D n * vPhiS D n b) * vInvSqrtN D)).

Definition vTauCons (D : V0033Step03Data) (n b : nat) : R :=
  vTauHat D n b * (vTau D n b - vMPi D n b + vMMu D n b).

Definition vWCons (D : V0033Step03Data) (n b : nat) : R :=
  ((- vEtaWOverBsqrtN D) * vWHat D n * vF D n b * vRho D n b *
   vDelta D n b * vPhiS D n b).

Definition vPiCons (D : V0033Step03Data) (n b : nat) : R :=
  ((- vEtaPiOverBsqrtM D) * vThetaPiHat D n * vK0 D n b * vRho D n b *
   vDelta D n b * vRact D n b * vInvSigPi2 D * vPsiS D n b).

Definition vJPhi (D : V0033Step03Data) (n b : nat) : R :=
  ((- vEtaWOverBsqrtN D) * vWHat D n * vF D n b * vRho D n b * vDelta D n b
   + vInvSqrtN D * vDeltaHat D n b * vW D n).

Definition vJPhiNext (D : V0033Step03Data) (n b : nat) : R :=
  ((- vGamma D) * vInvSqrtN D * vDeltaHat D n b * vW D n).

Definition vJPsi (D : V0033Step03Data) (n b : nat) : R :=
  ((- vEtaPiOverBsqrtM D) * vThetaPiHat D n * vK0 D n b * vRho D n b *
   vDelta D n b * vRact D n b * vInvSigPi2 D).

Definition vLHSInner (D : V0033Step03Data) (n b : nat) : R :=
  vWCons D n b + vPiCons D n b + vFCons D n b +
  vDeltaCons D n b + vTauCons D n b.

Definition vKInner (D : V0033Step03Data) (n b : nat) : R :=
  vFCons D n b +
  (vDeltaHat D n b * vDelta D n b - vDeltaHat D n b * vReward D n b) +
  vTauCons D n b.

Definition vFeatInner (D : V0033Step03Data) (n b : nat) : R :=
  vJPhi D n b * vPhiS D n b +
  vJPhiNext D n b * vPhiNext D n b +
  vJPsi D n b * vPsiS D n b.

Definition vSourceSum (D : V0033Step03Data) : R :=
  sumN (vn D) (fun n => vSourceTerm D n).

Definition vParSum (D : V0033Step03Data) : R :=
  sumN (vn D) (fun n => vParTerm D n).

Definition vSFourier (D : V0033Step03Data) : R :=
  vSourceSum D + vParSum D +
  sumN (vn D) (fun n => sumN (vb D) (fun b => vLHSInner D n b)).

Definition vSKin (D : V0033Step03Data) : R :=
  vSourceSum D + vParSum D +
  sumN (vn D) (fun n => sumN (vb D) (fun b => vKInner D n b)).

Definition vSFeat (D : V0033Step03Data) : R :=
  sumN (vn D) (fun n => sumN (vb D) (fun b => vFeatInner D n b)).

Theorem v0033_ngq_step03_fourier_trace_split :
  forall D : V0033Step03Data,
    vSFourier D = vSKin D + vSFeat D.
Proof.
  intros D.
  unfold vSFourier, vSKin, vSFeat, vSourceSum, vParSum.
  assert (Hb : forall n : nat,
    sumN (vb D) (fun b => vLHSInner D n b) =
    sumN (vb D) (fun b => vKInner D n b) +
    sumN (vb D) (fun b => vFeatInner D n b)).
  { intro n.
    transitivity
      (sumN (vb D) (fun b => vKInner D n b + vFeatInner D n b)).
    - apply sumN_ext.
      intros b Hb0.
      unfold vLHSInner, vKInner, vFeatInner, vWCons, vPiCons,
             vFCons, vDeltaCons, vTauCons, vJPhi, vJPhiNext, vJPsi.
      ring.
    - rewrite sumN_plus.
      reflexivity.
  }
  assert (Hn :
    sumN (vn D) (fun n => sumN (vb D) (fun b => vLHSInner D n b)) =
    sumN (vn D) (fun n => sumN (vb D) (fun b => vKInner D n b)) +
    sumN (vn D) (fun n => sumN (vb D) (fun b => vFeatInner D n b))).
  { transitivity
      (sumN (vn D) (fun n =>
         sumN (vb D) (fun b => vKInner D n b) +
         sumN (vb D) (fun b => vFeatInner D n b))).
    - apply sumN_ext.
      intros n Hn0.
      apply Hb.
    - rewrite sumN_plus.
      reflexivity.
  }
  rewrite Hn.
  ring.
Qed.
