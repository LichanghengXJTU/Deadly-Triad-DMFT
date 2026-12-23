From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step03_alpha_w (N B : nat) (eta_w rho Delta : R) : R :=
  eta_w * rho * Delta / (INR B * sqrt (INR N)).

Definition step03_alpha_pi
  (M B : nat) (eta_pi Ftr rho Delta Rrew sigpi : R) : R :=
  eta_pi * Ftr * rho * Delta * Rrew /
  (INR B * sqrt (INR M) * sigpi ^ 2).

Definition step03_beta_phi (N : nat) (Delta_hat : R) : R :=
  Delta_hat / sqrt (INR N).

Definition step03_beta_phiprime
  (N : nat) (gamma Delta_hat : R) : R :=
  gamma * Delta_hat / sqrt (INR N).

Definition step03_beta_psi (M : nat) (tau_hat : R) : R :=
  tau_hat / sqrt (INR M).

Definition step03_Jphi
  (N B : nat) (eta_w rho Delta Delta_hat : R)
  (X Xhat : Param3) : Vec :=
  fun j => (- step03_alpha_w N B eta_w rho Delta) * p_w Xhat j
         + step03_beta_phi N Delta_hat * p_w X j.

Definition step03_Jphiprime
  (N : nat) (gamma Delta_hat : R) (X : Param3) : Vec :=
  fun j => (- step03_beta_phiprime N gamma Delta_hat) * p_w X j.

Definition step03_Jpsi
  (M B : nat) (eta_pi Ftr rho Delta Rrew sigpi tau_hat : R)
  (X Xhat : Param3) : Vec :=
  fun j => (- step03_alpha_pi M B eta_pi Ftr rho Delta Rrew sigpi) * p_pi Xhat j
         + step03_beta_psi M tau_hat * (p_pi X j - p_mu X j).

Definition step03_S_kin
  (N M : nat)
  (eta_mu gamma rho Ftr Fnext Fhat i_n Delta_val r_n Delta_hat tau_val tau_hat bmu : R)
  (X Xnext Xhat : Param3) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  + dot M (p_pi Xhat) (fun j => p_pi Xnext j - p_pi X j)
  + dot M (p_mu Xhat) (fun j => p_mu Xnext j - p_mu X j - eta_mu * (p_pi X j - p_mu X j))
  + Fhat * (Fnext - i_n - gamma * rho * Ftr)
  + Delta_hat * (Delta_val - r_n)
  + tau_hat * (tau_val - bmu).

Definition step03_S_feat
  (N M B : nat)
  (eta_w eta_pi rho Delta Ftr Rrew sigpi Delta_hat gamma tau_hat : R)
  (X Xhat : Param3) (phi phiprime psi : Vec) : R :=
  dot N phi (step03_Jphi N B eta_w rho Delta Delta_hat X Xhat)
  + dot N phiprime (step03_Jphiprime N gamma Delta_hat X)
  + dot M psi (step03_Jpsi M B eta_pi Ftr rho Delta Rrew sigpi tau_hat X Xhat).

Definition step03_S_full
  (N M B : nat)
  (gamma eta_w eta_pi eta_mu rho Delta Ftr Rrew sigpi : R)
  (Fnext Fhat i_n Delta_val r_n Delta_hat tau_val tau_hat bmu : R)
  (X Xnext Xhat : Param3) (phi phiprime psi : Vec) : R :=
  dot N (p_w Xhat)
    (fun j => p_w Xnext j - p_w X j
              - step03_alpha_w N B eta_w rho Delta * phi j)
  + dot M (p_pi Xhat)
    (fun j => p_pi Xnext j - p_pi X j
              - step03_alpha_pi M B eta_pi Ftr rho Delta Rrew sigpi * psi j)
  + dot M (p_mu Xhat)
    (fun j => p_mu Xnext j - p_mu X j - eta_mu * (p_pi X j - p_mu X j))
  + Fhat * (Fnext - i_n - gamma * rho * Ftr)
  + Delta_hat * (Delta_val - r_n)
  - step03_beta_phiprime N gamma Delta_hat * dot N (p_w X) phiprime
  + step03_beta_phi N Delta_hat * dot N (p_w X) phi
  + tau_hat * (tau_val - bmu)
  + step03_beta_psi M tau_hat
      * dot M psi (fun j => p_pi X j - p_mu X j).

Theorem v0177_ngq_step03_fourier_trace_split :
  forall (N M B : nat)
    (gamma eta_w eta_pi eta_mu rho Delta Ftr Rrew sigpi : R)
    (Fnext Fhat i_n Delta_val r_n Delta_hat tau_val tau_hat bmu : R)
    (X Xnext Xhat : Param3)
    (phi phiprime psi : Vec),
    step03_S_full N M B gamma eta_w eta_pi eta_mu rho Delta Ftr Rrew sigpi
      Fnext Fhat i_n Delta_val r_n Delta_hat tau_val tau_hat bmu
      X Xnext Xhat phi phiprime psi =
    step03_S_kin N M eta_mu gamma rho Ftr Fnext Fhat i_n Delta_val r_n Delta_hat
      tau_val tau_hat bmu X Xnext Xhat
    + step03_S_feat N M B eta_w eta_pi rho Delta Ftr Rrew sigpi Delta_hat gamma tau_hat
      X Xhat phi phiprime psi.
Proof.
  intros N M B gamma eta_w eta_pi eta_mu rho Delta Ftr Rrew sigpi
         Fnext Fhat i_n Delta_val r_n Delta_hat tau_val tau_hat bmu
         X Xnext Xhat phi phiprime psi.
  unfold step03_S_full, step03_S_kin, step03_S_feat, dot,
         step03_Jphi, step03_Jphiprime, step03_Jpsi.
  assert (H1 :
    sumN N (fun j : nat =>
      p_w Xhat j * (p_w Xnext j - p_w X j
                    - step03_alpha_w N B eta_w rho Delta * phi j)) =
    sumN N (fun j : nat => p_w Xhat j * (p_w Xnext j - p_w X j))
    - step03_alpha_w N B eta_w rho Delta
        * sumN N (fun j : nat => p_w Xhat j * phi j)).
  { transitivity
      (sumN N (fun j : nat =>
         p_w Xhat j * (p_w Xnext j - p_w X j)
         - step03_alpha_w N B eta_w rho Delta * (p_w Xhat j * phi j))).
    - apply sumN_ext; intros j Hj; ring.
    - rewrite sumN_minus, sumN_scale_l; reflexivity. }
  assert (H2 :
    sumN M (fun j : nat =>
      p_pi Xhat j * (p_pi Xnext j - p_pi X j
                     - step03_alpha_pi M B eta_pi Ftr rho Delta Rrew sigpi * psi j)) =
    sumN M (fun j : nat => p_pi Xhat j * (p_pi Xnext j - p_pi X j))
    - step03_alpha_pi M B eta_pi Ftr rho Delta Rrew sigpi
        * sumN M (fun j : nat => p_pi Xhat j * psi j)).
  { transitivity
      (sumN M (fun j : nat =>
         p_pi Xhat j * (p_pi Xnext j - p_pi X j)
         - step03_alpha_pi M B eta_pi Ftr rho Delta Rrew sigpi
             * (p_pi Xhat j * psi j))).
    - apply sumN_ext; intros j Hj; ring.
    - rewrite sumN_minus, sumN_scale_l; reflexivity. }
  assert (H3 :
    sumN N (fun j : nat =>
      phi j * ((- step03_alpha_w N B eta_w rho Delta) * p_w Xhat j
               + step03_beta_phi N Delta_hat * p_w X j)) =
    (- step03_alpha_w N B eta_w rho Delta)
      * sumN N (fun j : nat => p_w Xhat j * phi j)
    + step03_beta_phi N Delta_hat
      * sumN N (fun j : nat => p_w X j * phi j)).
  { transitivity
      (sumN N (fun j : nat =>
         (- step03_alpha_w N B eta_w rho Delta) * (p_w Xhat j * phi j)
         + step03_beta_phi N Delta_hat * (p_w X j * phi j))).
    - apply sumN_ext; intros j Hj; ring.
    - rewrite sumN_plus; repeat rewrite sumN_scale_l; reflexivity. }
  assert (H4 :
    sumN N (fun j : nat =>
      phiprime j * ((- step03_beta_phiprime N gamma Delta_hat) * p_w X j)) =
    (- step03_beta_phiprime N gamma Delta_hat)
      * sumN N (fun j : nat => p_w X j * phiprime j)).
  { transitivity
      (sumN N (fun j : nat =>
         (- step03_beta_phiprime N gamma Delta_hat) * (p_w X j * phiprime j))).
    - apply sumN_ext; intros j Hj; ring.
    - rewrite sumN_scale_l; reflexivity. }
  assert (H5 :
    sumN M (fun j : nat =>
      psi j * ((- step03_alpha_pi M B eta_pi Ftr rho Delta Rrew sigpi) * p_pi Xhat j
               + step03_beta_psi M tau_hat * (p_pi X j - p_mu X j))) =
    (- step03_alpha_pi M B eta_pi Ftr rho Delta Rrew sigpi)
      * sumN M (fun j : nat => p_pi Xhat j * psi j)
    + step03_beta_psi M tau_hat
      * sumN M (fun j : nat => psi j * (p_pi X j - p_mu X j))).
  { transitivity
      (sumN M (fun j : nat =>
         (- step03_alpha_pi M B eta_pi Ftr rho Delta Rrew sigpi)
             * (p_pi Xhat j * psi j)
         + step03_beta_psi M tau_hat * (psi j * (p_pi X j - p_mu X j)))).
    - apply sumN_ext; intros j Hj; ring.
    - rewrite sumN_plus; repeat rewrite sumN_scale_l; reflexivity. }
  rewrite H1, H2, H3, H4, H5.
  ring.
Qed.
