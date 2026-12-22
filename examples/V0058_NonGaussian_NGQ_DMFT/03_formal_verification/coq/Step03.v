From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record Step03_BatchFields := Step03_mkBatch {
  Step03_F : nat -> R;
  Step03_Fnext : nat -> R;
  Step03_Iprime : nat -> R;
  Step03_rho : nat -> R;
  Step03_Delta : nat -> R;
  Step03_r : nat -> R;
  Step03_tau : nat -> R;
  Step03_Fhat : nat -> R;
  Step03_Delhat : nat -> R;
  Step03_tauhat : nat -> R;
  Step03_k0 : nat -> R;
  Step03_Ract : nat -> R
}.

Definition Step03_dyn (N M : nat) (Xhat Xnext X : Param3) : R :=
  dot N (p_w Xhat) (fun j : nat => p_w Xnext j - p_w X j)
  + dot M (p_pi Xhat) (fun j : nat => p_pi Xnext j - p_pi X j)
  + dot M (p_mu Xhat) (fun j : nat => p_mu Xnext j - p_mu X j).

Definition Step03_trace_b (gamma : R) (aux : Step03_BatchFields) (b : nat) : R :=
  Step03_Fhat aux b *
    (Step03_Fnext aux b - Step03_Iprime aux b
     - gamma * Step03_rho aux b * Step03_F aux b).

Definition Step03_delta_b (aux : Step03_BatchFields) (b : nat) : R :=
  Step03_Delhat aux b * (Step03_Delta aux b - Step03_r aux b).

Definition Step03_tau_res_b (b_mu : R) (aux : Step03_BatchFields) (b : nat) : R :=
  Step03_tauhat aux b * (Step03_tau aux b - b_mu).

Definition Step03_kin_b (gamma b_mu : R) (aux : Step03_BatchFields) (b : nat) : R :=
  Step03_trace_b gamma aux b
  + Step03_delta_b aux b
  + Step03_tau_res_b b_mu aux b.

Definition Step03_Jphi (N B : nat) (eta_w : R) (X Xhat : Param3)
    (aux : Step03_BatchFields) (b : nat) : Vec :=
  fun j : nat =>
    (1 / sqrt (INR N)) * Step03_Delhat aux b * p_w X j
    - (eta_w / (INR B * sqrt (INR N))) * Step03_F aux b
      * Step03_rho aux b * Step03_Delta aux b * p_w Xhat j.

Definition Step03_Jphip (N : nat) (gamma : R) (X : Param3)
    (aux : Step03_BatchFields) (b : nat) : Vec :=
  fun j : nat =>
    - (gamma / sqrt (INR N)) * Step03_Delhat aux b * p_w X j.

Definition Step03_Jpsi (M B : nat) (eta_pi sig_pi : R) (X Xhat : Param3)
    (aux : Step03_BatchFields) (b : nat) : Vec :=
  fun j : nat =>
    - (eta_pi / (INR B * sqrt (INR M) * sig_pi ^ 2))
        * Step03_k0 aux b * Step03_rho aux b * Step03_Delta aux b
        * Step03_Ract aux b * p_pi Xhat j
    + (Step03_tauhat aux b / sqrt (INR M)) * (p_pi X j - p_mu X j).

Definition Step03_feature_b (N M B : nat)
    (gamma eta_w eta_pi sig_pi : R) (X Xhat : Param3)
    (aux : Step03_BatchFields) (phi phip psi : nat -> Vec) (b : nat) : R :=
  dot N (Step03_Jphi N B eta_w X Xhat aux b) (phi b)
  + dot N (Step03_Jphip N gamma X aux b) (phip b)
  + dot M (Step03_Jpsi M B eta_pi sig_pi X Xhat aux b) (psi b).

Definition Step03_total_expanded (N M B : nat)
    (gamma b_mu eta_w eta_pi sig_pi : R) (Xnext X Xhat : Param3)
    (aux : Step03_BatchFields) (phi phip psi : nat -> Vec) : R :=
  Step03_dyn N M Xhat Xnext X
  + sumN B (fun b : nat => Step03_kin_b gamma b_mu aux b)
  + sumN B
      (fun b : nat =>
         Step03_feature_b N M B gamma eta_w eta_pi sig_pi
           X Xhat aux phi phip psi b).

Definition Step03_kin_total (N M B : nat) (gamma b_mu : R)
    (Xnext X Xhat : Param3) (aux : Step03_BatchFields) : R :=
  Step03_dyn N M Xhat Xnext X
  + sumN B (fun b : nat => Step03_kin_b gamma b_mu aux b).

Theorem v0058_ngq_step03_fourier_trace_split :
  forall (N M B : nat)
         (gamma b_mu eta_w eta_pi sig_pi : R)
         (Xnext X Xhat : Param3)
         (aux : Step03_BatchFields)
         (phi phip psi : nat -> Vec),
    Step03_total_expanded N M B gamma b_mu eta_w eta_pi sig_pi
      Xnext X Xhat aux phi phip psi =
      Step03_dyn N M Xhat Xnext X
      + sumN B (fun b : nat => Step03_kin_b gamma b_mu aux b)
      + sumN B
          (fun b : nat =>
             Step03_feature_b N M B gamma eta_w eta_pi sig_pi
               X Xhat aux phi phip psi b)
    /\ Step03_kin_total N M B gamma b_mu Xnext X Xhat aux =
      Step03_dyn N M Xhat Xnext X
      + sumN B (fun b : nat => Step03_kin_b gamma b_mu aux b).
Proof.
  intros.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold Step03_total_expanded.
    reflexivity.
  - unfold Step03_kin_total.
    reflexivity.
Qed.
