From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record step03_NGQData : Type := step03_mkNGQData {
  step03_F : R;
  step03_Fnext : R;
  step03_i : R;
  step03_Delta : R;
  step03_r : R;
  step03_tau : R;
  step03_a : R;
  step03_Ract : R;
  step03_Fhat : R;
  step03_Deltahat : R;
  step03_tauhat : R;
  step03_Rhat : R;
  step03_rho : R
}.

Definition step03_param_kin (N : nat) (X Xnext Xhat : Param3) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  + dot N (p_pi Xhat) (fun j => p_pi Xnext j - p_pi X j)
  + dot N (p_mu Xhat) (fun j => p_mu Xnext j - p_mu X j).

Definition step03_ngq_kin (gamma b_mu : R) (y : step03_NGQData) : R :=
  step03_Fhat y
    * (step03_Fnext y - step03_i y - gamma * step03_rho y * step03_F y)
  + step03_Deltahat y * (step03_Delta y - step03_r y)
  + step03_tauhat y * (step03_tau y - b_mu)
  + step03_Rhat y * (step03_Ract y - step03_a y).

Definition step03_Jphi
    (B : nat) (eta_w k0 : R) (X Xh : Param3) (y : step03_NGQData) : Vec :=
  fun j : nat =>
    step03_Deltahat y * p_w X j
    - (eta_w / INR B) * k0 * step03_rho y * step03_Delta y * p_w Xh j.

Definition step03_Jphip
    (gamma : R) (X : Param3) (y : step03_NGQData) : Vec :=
  fun j : nat => - gamma * step03_Deltahat y * p_w X j.

Definition step03_Jpsi
    (B : nat) (eta_pi sigpi2 : R) (X Xh : Param3)
    (y : step03_NGQData) : Vec :=
  fun j : nat =>
    step03_tauhat y * (p_pi X j - p_mu X j)
    + step03_Rhat y * p_pi X j
    - (eta_pi / INR B) * step03_F y * step03_rho y * step03_Delta y
      * (step03_Ract y / sigpi2) * p_pi Xh j.

Definition step03_feature
    (N M B : nat) (gamma eta_w eta_pi k0 sigpi2 : R)
    (X Xh : Param3) (y : step03_NGQData)
    (phi_cur phi_next psi_cur : Vec) : R :=
  (1 / sqrt (INR N))
    * (dot N (step03_Jphi B eta_w k0 X Xh y) phi_cur
       + dot N (step03_Jphip gamma X y) phi_next)
  + (1 / sqrt (INR M))
    * dot M (step03_Jpsi B eta_pi sigpi2 X Xh y) psi_cur.

Theorem v0116_ngq_step03_fourier_trace_split :
  forall (L B N M : nat)
         (gamma b_mu eta_w eta_pi k0 sigpi2 : R)
         (X_path Xhat_path : nat -> Param3)
         (Y_path : nat -> nat -> step03_NGQData)
         (phi_cur phi_next psi_cur : nat -> nat -> Vec),
    sumN L (fun n : nat =>
      step03_param_kin N (X_path n) (X_path (S n)) (Xhat_path n)
      + sumN B (fun b : nat =>
          step03_ngq_kin gamma b_mu (Y_path n b)
          + step03_feature N M B gamma eta_w eta_pi k0 sigpi2
              (X_path n) (Xhat_path n) (Y_path n b)
              (phi_cur n b) (phi_next n b) (psi_cur n b)))
    =
    sumN L (fun n : nat =>
      step03_param_kin N (X_path n) (X_path (S n)) (Xhat_path n))
    + (sumN L (fun n : nat => sumN B (fun b : nat =>
          step03_ngq_kin gamma b_mu (Y_path n b)))
       + sumN L (fun n : nat => sumN B (fun b : nat =>
          step03_feature N M B gamma eta_w eta_pi k0 sigpi2
              (X_path n) (Xhat_path n) (Y_path n b)
              (phi_cur n b) (phi_next n b) (psi_cur n b)))).
Proof.
  intros.
  rewrite sumN_plus.
  assert (Hinner :
    sumN L (fun n : nat => sumN B (fun b : nat =>
      step03_ngq_kin gamma b_mu (Y_path n b)
      + step03_feature N M B gamma eta_w eta_pi k0 sigpi2
          (X_path n) (Xhat_path n) (Y_path n b)
          (phi_cur n b) (phi_next n b) (psi_cur n b)))
    =
    sumN L (fun n : nat =>
      sumN B (fun b : nat => step03_ngq_kin gamma b_mu (Y_path n b))
      + sumN B (fun b : nat =>
          step03_feature N M B gamma eta_w eta_pi k0 sigpi2
              (X_path n) (Xhat_path n) (Y_path n b)
              (phi_cur n b) (phi_next n b) (psi_cur n b)))).
  { apply sumN_ext.
    intros n Hn.
    apply sumN_plus. }
  rewrite Hinner.
  rewrite sumN_plus.
  reflexivity.
Qed.
