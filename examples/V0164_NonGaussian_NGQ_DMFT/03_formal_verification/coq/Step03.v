From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step03_act_at (N : nat) (eta_mu : R) (x x' xhat : Param3) : R :=
  dot N (p_w xhat) (fun j => p_w x' j - p_w x j)
  + dot N (p_pi xhat) (fun j => p_pi x' j - p_pi x j)
  + dot N (p_mu xhat)
      (fun j => p_mu x' j - p_mu x j - eta_mu * (p_pi x j - p_mu x j)).

Definition step03_traj_at
    (Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat gamma rho : R) : R :=
  Delta_hat * (Delta - r)
  + tau_hat * (tau - b_n)
  + Fhat * (Fnext - in_val - gamma * rho * Fcur).

Definition step03_feat_at
    (N : nat) (jphi jphip jpsi ph ph2 ps : Vec) : R :=
  dot N jphi ph + dot N jphip ph2 + dot N jpsi ps.

Definition step03_act_term
    (N : nat) (ci eta_mu : R) (X X' Xhat : nat -> Param3) (n : nat) : R :=
  ci * step03_act_at N eta_mu (X n) (X' n) (Xhat n).

Definition step03_traj_term
    (ci gamma rho : R)
    (Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat : nat -> nat -> R)
    (n b : nat) : R :=
  ci * step03_traj_at
         (Delta n b) (r n b) (Delta_hat n b) (tau n b) (tau_hat n b)
         (b_n n b) (Fcur n b) (Fnext n b) (in_val n b) (Fhat n b)
         gamma rho.

Definition step03_feat_term
    (N : nat) (ci : R)
    (Jphi Jphip Jpsi ph ph2 ps : nat -> nat -> Vec)
    (n b : nat) : R :=
  ci * step03_feat_at N
         (Jphi n b) (Jphip n b) (Jpsi n b)
         (ph n b) (ph2 n b) (ps n b).

Definition step03_act_total
    (N : nat) (ci eta_mu : R) (X X' Xhat : nat -> Param3) : R :=
  sumN N (fun n => step03_act_term N ci eta_mu X X' Xhat n).

Definition step03_traj_total
    (N B : nat) (ci gamma rho : R)
    (Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat : nat -> nat -> R) : R :=
  sumN N (fun n =>
    sumN B (fun b =>
      step03_traj_term ci gamma rho
        Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat n b)).

Definition step03_feat_total
    (N B : nat) (ci : R)
    (Jphi Jphip Jpsi ph ph2 ps : nat -> nat -> Vec) : R :=
  sumN N (fun n =>
    sumN B (fun b =>
      step03_feat_term N ci Jphi Jphip Jpsi ph ph2 ps n b)).

Definition step03_fourier_raw
    (N B : nat) (ci eta_mu gamma rho : R)
    (X X' Xhat : nat -> Param3)
    (Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat : nat -> nat -> R)
    (Jphi Jphip Jpsi ph ph2 ps : nat -> nat -> Vec) : R :=
  sumN N (fun n =>
    step03_act_term N ci eta_mu X X' Xhat n
    + sumN B (fun b =>
        step03_traj_term ci gamma rho
          Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat n b
        + step03_feat_term N ci Jphi Jphip Jpsi ph ph2 ps n b)).

Lemma step03_sum_split :
  forall (N B : nat) (A : nat -> R) (T : nat -> nat -> R) (Ffun : nat -> nat -> R),
    sumN N (fun n => A n + sumN B (fun b => T n b + Ffun n b)) =
    (sumN N A + sumN N (fun n => sumN B (fun b => T n b)))
    + sumN N (fun n => sumN B (fun b => Ffun n b)).
Proof.
  intros N B A T Ffun.
  rewrite sumN_plus.
  assert (Hsum :
    sumN N (fun n => sumN B (fun b => T n b + Ffun n b)) =
    sumN N (fun n => sumN B (fun b => T n b) + sumN B (fun b => Ffun n b))).
  { apply sumN_ext.
    intros n Hn.
    apply sumN_plus. }
  rewrite Hsum.
  rewrite sumN_plus.
  ring.
Qed.

Theorem v0164_ngq_step03_fourier_trace_split :
  forall
    (N B : nat) (ci eta_mu gamma rho : R)
    (X X' Xhat : nat -> Param3)
    (Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat : nat -> nat -> R)
    (Jphi Jphip Jpsi ph ph2 ps : nat -> nat -> Vec),
    step03_fourier_raw N B ci eta_mu gamma rho X X' Xhat
      Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat
      Jphi Jphip Jpsi ph ph2 ps
    =
    (step03_act_total N ci eta_mu X X' Xhat
     + step03_traj_total N B ci gamma rho
         Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat)
    + step03_feat_total N B ci Jphi Jphip Jpsi ph ph2 ps.
Proof.
  intros N B ci eta_mu gamma rho X X' Xhat
    Delta r Delta_hat tau tau_hat b_n Fcur Fnext in_val Fhat
    Jphi Jphip Jpsi ph ph2 ps.
  unfold step03_fourier_raw, step03_act_total,
    step03_traj_total, step03_feat_total.
  apply step03_sum_split.
Qed.
