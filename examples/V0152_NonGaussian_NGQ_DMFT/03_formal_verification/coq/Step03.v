From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step03_dot_scale :
  forall (n : nat) (a : R) (u g : Vec),
    dot n (fun j : nat => a * u j) g = a * dot n u g.
Proof.
  intros n a u g.
  unfold dot.
  assert (Hext :
    sumN n (fun j : nat => (a * u j) * g j) =
    sumN n (fun j : nat => a * (u j * g j))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hext.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Lemma Step03_dot_affine :
  forall (n : nat) (a c : R) (u v g : Vec),
    dot n (fun j : nat => a * u j - c * v j) g =
    a * dot n u g - c * dot n v g.
Proof.
  intros n a c u v g.
  unfold dot.
  assert (Hext :
    sumN n (fun j : nat => (a * u j - c * v j) * g j) =
    sumN n (fun j : nat => a * (u j * g j) - c * (v j * g j))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hext.
  rewrite sumN_minus.
  rewrite sumN_scale_l.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Record Step03_Cell := Step03_mkCell {
  Step03_X : Param3;
  Step03_Xhat_b : Param3;
  Step03_Xhat_b1 : Param3;
  Step03_lam_w : Vec;
  Step03_lam_pi : Vec;
  Step03_lam_mu : Vec;
  Step03_phi : Vec;
  Step03_phi_prime : Vec;
  Step03_psi : Vec;
  Step03_Delta_hat : R;
  Step03_tau_hat : R;
  Step03_F_hat : R;
  Step03_Delta : R;
  Step03_reward : R;
  Step03_tau : R;
  Step03_F_b : R;
  Step03_F_b1 : R;
  Step03_i_next : R;
  Step03_rho : R;
  Step03_R_act : R
}.

Definition Step03_Kkin_cell
    (gamma eta_mu b_mu : R) (n : nat) (c : Step03_Cell) : R :=
  Step03_Delta_hat c * (Step03_Delta c - Step03_reward c)
  + Step03_tau_hat c * (Step03_tau c - (1 - eta_mu) ^ n * b_mu)
  + Step03_F_hat c *
      (Step03_F_b1 c - Step03_i_next c - gamma * Step03_rho c * Step03_F_b c).

Definition Step03_Lparam_cell
    (N M : nat) (eta_mu : R) (c : Step03_Cell) : R :=
  dot N (Step03_lam_w c)
    (fun j : nat => p_w (Step03_Xhat_b1 c) j - p_w (Step03_Xhat_b c) j)
  + dot M (Step03_lam_pi c)
    (fun j : nat => p_pi (Step03_Xhat_b1 c) j - p_pi (Step03_Xhat_b c) j)
  + dot M (Step03_lam_mu c)
    (fun j : nat =>
      p_mu (Step03_Xhat_b1 c) j - p_mu (Step03_Xhat_b c) j
      - eta_mu * (p_pi (Step03_X c) j - p_mu (Step03_X c) j)).

Definition Step03_Skin_cell
    (N M : nat) (gamma eta_mu b_mu : R) (n : nat) (c : Step03_Cell) : R :=
  Step03_Kkin_cell gamma eta_mu b_mu n c
  + Step03_Lparam_cell N M eta_mu c.

Definition Step03_cw (B : nat) (eta_w rho Delta : R) : R :=
  (eta_w / INR B) * rho * Delta.

Definition Step03_cpi
    (B : nat) (eta_pi sig_pi : R) (c : Step03_Cell) : R :=
  eta_pi * Step03_F_b c * Step03_rho c * Step03_Delta c * Step03_R_act c
  / (INR B * sig_pi ^ 2).

Definition Step03_Jphi_vec
    (B : nat) (eta_w : R) (c : Step03_Cell) : Vec :=
  fun j : nat =>
    Step03_Delta_hat c * p_w (Step03_X c) j
    - Step03_cw B eta_w (Step03_rho c) (Step03_Delta c) * Step03_lam_w c j.

Definition Step03_Jphip_vec
    (gamma : R) (c : Step03_Cell) : Vec :=
  fun j : nat =>
    ((- gamma) * Step03_Delta_hat c) * p_w (Step03_X c) j.

Definition Step03_Jpsi_vec
    (B : nat) (eta_pi sig_pi : R) (c : Step03_Cell) : Vec :=
  fun j : nat =>
    Step03_tau_hat c * (p_pi (Step03_X c) j - p_mu (Step03_X c) j)
    - Step03_cpi B eta_pi sig_pi c * Step03_lam_pi c j.

Definition Step03_Sfeat_cell
    (N M B : nat) (gamma eta_w eta_pi sig_pi : R) (c : Step03_Cell) : R :=
  dot N (Step03_Jphi_vec B eta_w c) (Step03_phi c) / sqrt (INR N)
  + dot N (Step03_Jphip_vec gamma c) (Step03_phi_prime c) / sqrt (INR N)
  + dot M (Step03_Jpsi_vec B eta_pi sig_pi c) (Step03_psi c) / sqrt (INR M).

Definition Step03_Sfeat_expanded
    (N M B : nat) (gamma eta_w eta_pi sig_pi : R) (c : Step03_Cell) : R :=
  (Step03_Delta_hat c * dot N (p_w (Step03_X c)) (Step03_phi c)
   - Step03_cw B eta_w (Step03_rho c) (Step03_Delta c)
       * dot N (Step03_lam_w c) (Step03_phi c)) / sqrt (INR N)
  + (((- gamma) * Step03_Delta_hat c)
       * dot N (p_w (Step03_X c)) (Step03_phi_prime c)) / sqrt (INR N)
  + (Step03_tau_hat c
       * dot M (fun j : nat =>
           p_pi (Step03_X c) j - p_mu (Step03_X c) j) (Step03_psi c)
     - Step03_cpi B eta_pi sig_pi c
       * dot M (Step03_lam_pi c) (Step03_psi c)) / sqrt (INR M).

Lemma Step03_Sfeat_expand :
  forall (N M B : nat) (gamma eta_w eta_pi sig_pi : R) (c : Step03_Cell),
    Step03_Sfeat_expanded N M B gamma eta_w eta_pi sig_pi c =
    Step03_Sfeat_cell N M B gamma eta_w eta_pi sig_pi c.
Proof.
  intros N M B gamma eta_w eta_pi sig_pi c.
  unfold Step03_Sfeat_expanded, Step03_Sfeat_cell.
  unfold Step03_Jphi_vec, Step03_Jphip_vec, Step03_Jpsi_vec.
  rewrite <- (Step03_dot_affine N (Step03_Delta_hat c)
      (Step03_cw B eta_w (Step03_rho c) (Step03_Delta c))
      (p_w (Step03_X c)) (Step03_lam_w c) (Step03_phi c)).
  rewrite <- (Step03_dot_scale N ((- gamma) * Step03_Delta_hat c)
      (p_w (Step03_X c)) (Step03_phi_prime c)).
  rewrite <- (Step03_dot_affine M (Step03_tau_hat c)
      (Step03_cpi B eta_pi sig_pi c)
      (fun j : nat => p_pi (Step03_X c) j - p_mu (Step03_X c) j)
      (Step03_lam_pi c) (Step03_psi c)).
  reflexivity.
Qed.

Definition Step03_Stot_expanded
    (N M B : nat) (gamma eta_w eta_pi eta_mu b_mu sig_pi : R)
    (n : nat) (c : Step03_Cell) : R :=
  Step03_Skin_cell N M gamma eta_mu b_mu n c
  + Step03_Sfeat_expanded N M B gamma eta_w eta_pi sig_pi c.

Lemma Step03_cell_split :
  forall (N M B : nat)
         (gamma eta_w eta_pi eta_mu b_mu sig_pi : R)
         (n : nat) (c : Step03_Cell),
    Step03_Stot_expanded N M B gamma eta_w eta_pi eta_mu b_mu sig_pi n c =
    Step03_Skin_cell N M gamma eta_mu b_mu n c
    + Step03_Sfeat_cell N M B gamma eta_w eta_pi sig_pi c.
Proof.
  intros N M B gamma eta_w eta_pi eta_mu b_mu sig_pi n c.
  unfold Step03_Stot_expanded.
  rewrite Step03_Sfeat_expand.
  reflexivity.
Qed.

Definition Step03_Fourier_total
    (N M K B : nat)
    (gamma eta_w eta_pi eta_mu b_mu sig_pi msrjd : R)
    (cells : nat -> nat -> Step03_Cell) : R :=
  msrjd
  + sumN K (fun n : nat =>
      sumN B (fun b : nat =>
        Step03_Stot_expanded N M B gamma eta_w eta_pi eta_mu b_mu sig_pi n
          (cells n b))).

Theorem v0152_ngq_step03_fourier_trace_split :
  forall (N M K B : nat)
         (gamma eta_w eta_pi eta_mu b_mu sig_pi msrjd : R)
         (cells : nat -> nat -> Step03_Cell),
    Step03_Fourier_total N M K B gamma eta_w eta_pi eta_mu b_mu sig_pi msrjd cells =
    msrjd
    + sumN K (fun n : nat =>
        sumN B (fun b : nat =>
          Step03_Skin_cell N M gamma eta_mu b_mu n (cells n b)
          + Step03_Sfeat_cell N M B gamma eta_w eta_pi sig_pi (cells n b))).
Proof.
  intros N M K B gamma eta_w eta_pi eta_mu b_mu sig_pi msrjd cells.
  unfold Step03_Fourier_total.
  assert (Hsum :
    sumN K (fun n : nat =>
      sumN B (fun b : nat =>
        Step03_Stot_expanded N M B gamma eta_w eta_pi eta_mu b_mu sig_pi n
          (cells n b))) =
    sumN K (fun n : nat =>
      sumN B (fun b : nat =>
        Step03_Skin_cell N M gamma eta_mu b_mu n (cells n b)
        + Step03_Sfeat_cell N M B gamma eta_w eta_pi sig_pi (cells n b)))).
  { apply sumN_ext. intros n Hn.
    apply sumN_ext. intros b Hb.
    apply Step03_cell_split. }
  rewrite Hsum.
  reflexivity.
Qed.
