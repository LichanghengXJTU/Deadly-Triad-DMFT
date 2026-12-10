From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Lemma ngq_sum_split_generic :
  forall (N M : nat) (base : R) (K F : nat -> nat -> R),
    base + sumN N (fun n => sumN M (fun b => K n b + F n b)) =
    (base + sumN N (fun n => sumN M (fun b => K n b))) +
    sumN N (fun n => sumN M (fun b => F n b)).
Proof.
  intros N M base K F.
  assert (H :
    sumN N (fun n => sumN M (fun b => K n b + F n b)) =
    sumN N (fun n => sumN M (fun b => K n b) + sumN M (fun b => F n b))).
  { apply sumN_ext. intros n Hn. apply sumN_plus. }
  assert (H2 :
    sumN N (fun n => sumN M (fun b => K n b) + sumN M (fun b => F n b)) =
    sumN N (fun n => sumN M (fun b => K n b)) +
    sumN N (fun n => sumN M (fun b => F n b))).
  { apply sumN_plus. }
  rewrite H.
  rewrite H2.
  ring.
Qed.

Definition ngq_baseTerm
  (N M : nat)
  (wHat thetaPiHat thetaMuHat : nat -> Vec)
  (w thetaPi thetaMu : nat -> Vec) : R :=
  sumN N (fun n =>
    dot N (wHat n) (fun j => w (S n) j - w n j) +
    dot M (thetaPiHat n) (fun j => thetaPi (S n) j - thetaPi n j) +
    dot M (thetaMuHat n) (fun j => thetaMu (S n) j - thetaMu n j)).

Definition ngq_kineticTerm
  (gamma bpi bmu : R)
  (F iSprime rho Delta r tau DeltaHat tauHat Fhat : nat -> nat -> R)
  (n b : nat) : R :=
  Fhat n b * (F n (S b) - iSprime n b - gamma * rho n b * F n b) +
  DeltaHat n b * (Delta n b - r n b) +
  tauHat n b * (tau n b - bpi + bmu).

Definition ngq_Jphi
  (N : nat) (eta_w B : R)
  (DeltaHat Fw : nat -> nat -> R)
  (wHat w : nat -> Vec)
  (n b : nat) : Vec :=
  fun j =>
    DeltaHat n b * w n j -
    (eta_w / (B * sqrt (INR N))) * Fw n b * wHat n j.

Definition ngq_Jphip
  (gamma : R)
  (DeltaHat : nat -> nat -> R)
  (w : nat -> Vec)
  (n b : nat) : Vec :=
  fun j =>
    (- gamma) * DeltaHat n b * w n j.

Definition ngq_Jpsi
  (M : nat) (eta_pi B : R)
  (Fpi : nat -> nat -> R)
  (thetaPiHat : nat -> Vec)
  (thetaMu thetaPi : nat -> Vec)
  (tauHat : nat -> nat -> R)
  (n b : nat) : Vec :=
  fun j =>
    (- (eta_pi / (B * sqrt (INR M)))) * Fpi n b * thetaPiHat n j +
    (tauHat n b / sqrt (INR M)) * (thetaMu n j - thetaPi n j).

Definition ngq_featureTerm
  (N M : nat) (B gamma eta_w eta_pi : R)
  (Fw Fpi DeltaHat tauHat : nat -> nat -> R)
  (wHat thetaPiHat : nat -> Vec)
  (w thetaMu thetaPi : nat -> Vec)
  (phi phiPrime psi : nat -> nat -> Vec)
  (n b : nat) : R :=
  dot N (ngq_Jphi N eta_w B DeltaHat Fw wHat w n b) (phi n b) +
  dot N (ngq_Jphip gamma DeltaHat w n b) (phiPrime n b) +
  dot M (ngq_Jpsi M eta_pi B Fpi thetaPiHat thetaMu thetaPi tauHat n b) (psi n b).

Theorem v0035_ngq_step03_fourier_trace_split :
  forall (N M : nat) (B gamma eta_w eta_pi bpi bmu : R)
         (wHat thetaPiHat thetaMuHat w thetaPi thetaMu : nat -> Vec)
         (phi phiPrime psi : nat -> nat -> Vec)
         (F Fw Fpi iSprime rho Delta r tau DeltaHat tauHat Fhat : nat -> nat -> R),
    ngq_baseTerm N M wHat thetaPiHat thetaMuHat w thetaPi thetaMu +
    sumN N (fun n =>
      sumN M (fun b =>
        ngq_kineticTerm gamma bpi bmu F iSprime rho Delta r tau DeltaHat tauHat Fhat n b +
        ngq_featureTerm N M B gamma eta_w eta_pi Fw Fpi DeltaHat tauHat
          wHat thetaPiHat w thetaMu thetaPi phi phiPrime psi n b)) =
    (ngq_baseTerm N M wHat thetaPiHat thetaMuHat w thetaPi thetaMu +
     sumN N (fun n =>
       sumN M (fun b =>
         ngq_kineticTerm gamma bpi bmu F iSprime rho Delta r tau DeltaHat tauHat Fhat n b))) +
    sumN N (fun n =>
      sumN M (fun b =>
        ngq_featureTerm N M B gamma eta_w eta_pi Fw Fpi DeltaHat tauHat
          wHat thetaPiHat w thetaMu thetaPi phi phiPrime psi n b)).
Proof.
  intros.
  apply (ngq_sum_split_generic N M
    (ngq_baseTerm N M wHat thetaPiHat thetaMuHat w thetaPi thetaMu)
    (ngq_kineticTerm gamma bpi bmu F iSprime rho Delta r tau DeltaHat tauHat Fhat)
    (ngq_featureTerm N M B gamma eta_w eta_pi Fw Fpi DeltaHat tauHat
       wHat thetaPiHat w thetaMu thetaPi phi phiPrime psi)).
Qed.
