From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_Q_feat (N : nat) (K : nat -> nat -> R)
    (s sp : nat -> nat) (Jphi Jphip Jpsi : nat -> Vec) : R :=
  sumN N (fun i => sumN N (fun j =>
    K (s i) (s j) * dot N (Jphi i) (Jphi j) +
    K (s i) (s j) * dot N (Jpsi i) (Jpsi j) +
    K (s i) (sp j) * dot N (Jphi i) (Jphip j) +
    K (sp i) (s j) * dot N (Jphip i) (Jphi j) +
    K (sp i) (sp j) * dot N (Jphip i) (Jphip j))).

Definition Step04_Q_phi_phi (N : nat) (K : nat -> nat -> R)
    (s sp : nat -> nat) (Jphi Jphip Jpsi : nat -> Vec) : R :=
  sumN N (fun i => sumN N (fun j =>
    K (s i) (s j) * dot N (Jphi i) (Jphi j))).

Definition Step04_Q_psi_psi (N : nat) (K : nat -> nat -> R)
    (s sp : nat -> nat) (Jphi Jphip Jpsi : nat -> Vec) : R :=
  sumN N (fun i => sumN N (fun j =>
    K (s i) (s j) * dot N (Jpsi i) (Jpsi j))).

Definition Step04_Q_phi_phip (N : nat) (K : nat -> nat -> R)
    (s sp : nat -> nat) (Jphi Jphip Jpsi : nat -> Vec) : R :=
  sumN N (fun i => sumN N (fun j =>
    K (s i) (sp j) * dot N (Jphi i) (Jphip j))).

Definition Step04_Q_phip_phi (N : nat) (K : nat -> nat -> R)
    (s sp : nat -> nat) (Jphi Jphip Jpsi : nat -> Vec) : R :=
  sumN N (fun i => sumN N (fun j =>
    K (sp i) (s j) * dot N (Jphip i) (Jphi j))).

Definition Step04_Q_phip_phip (N : nat) (K : nat -> nat -> R)
    (s sp : nat -> nat) (Jphi Jphip Jpsi : nat -> Vec) : R :=
  sumN N (fun i => sumN N (fun j =>
    K (sp i) (sp j) * dot N (Jphip i) (Jphip j))).

Theorem v0200_step04_gaussian_bilinear_expansion :
  forall (N : nat) (K : nat -> nat -> R)
         (s sp : nat -> nat) (Jphi Jphip Jpsi : nat -> Vec),
  (Step04_Q_feat N K s sp Jphi Jphip Jpsi =
    Step04_Q_phi_phi N K s sp Jphi Jphip Jpsi +
    Step04_Q_psi_psi N K s sp Jphi Jphip Jpsi +
    Step04_Q_phi_phip N K s sp Jphi Jphip Jpsi +
    Step04_Q_phip_phi N K s sp Jphi Jphip Jpsi +
    Step04_Q_phip_phip N K s sp Jphi Jphip Jpsi) /\
  (exp (- (1 / 2) * Step04_Q_feat N K s sp Jphi Jphip Jpsi) =
    exp (- (1 / 2) * Step04_Q_phi_phi N K s sp Jphi Jphip Jpsi) *
    exp (- (1 / 2) *
      (Step04_Q_psi_psi N K s sp Jphi Jphip Jpsi +
       Step04_Q_phi_phip N K s sp Jphi Jphip Jpsi +
       Step04_Q_phip_phi N K s sp Jphi Jphip Jpsi +
       Step04_Q_phip_phip N K s sp Jphi Jphip Jpsi))).
Proof.
  intros N K s sp Jphi Jphip Jpsi.
  assert (Hq :
    Step04_Q_feat N K s sp Jphi Jphip Jpsi =
      Step04_Q_phi_phi N K s sp Jphi Jphip Jpsi +
      Step04_Q_psi_psi N K s sp Jphi Jphip Jpsi +
      Step04_Q_phi_phip N K s sp Jphi Jphip Jpsi +
      Step04_Q_phip_phi N K s sp Jphi Jphip Jpsi +
      Step04_Q_phip_phip N K s sp Jphi Jphip Jpsi).
  { unfold Step04_Q_feat, Step04_Q_phi_phi, Step04_Q_psi_psi,
            Step04_Q_phi_phip, Step04_Q_phip_phi, Step04_Q_phip_phip.
    repeat rewrite <- sumN_plus.
    apply sumN_ext; intros i Hi.
    repeat rewrite sumN_plus.
    reflexivity. }
  split.
  - exact Hq.
  - rewrite Hq.
    replace (- (1 / 2) *
      (Step04_Q_phi_phi N K s sp Jphi Jphip Jpsi +
       Step04_Q_psi_psi N K s sp Jphi Jphip Jpsi +
       Step04_Q_phi_phip N K s sp Jphi Jphip Jpsi +
       Step04_Q_phip_phi N K s sp Jphi Jphip Jpsi +
       Step04_Q_phip_phip N K s sp Jphi Jphip Jpsi))
      with
      (- (1 / 2) * Step04_Q_phi_phi N K s sp Jphi Jphip Jpsi +
       - (1 / 2) *
         (Step04_Q_psi_psi N K s sp Jphi Jphip Jpsi +
          Step04_Q_phi_phip N K s sp Jphi Jphip Jpsi +
          Step04_Q_phip_phi N K s sp Jphi Jphip Jpsi +
          Step04_Q_phip_phip N K s sp Jphi Jphip Jpsi)) by lra.
    rewrite exp_plus.
    reflexivity.
Qed.
