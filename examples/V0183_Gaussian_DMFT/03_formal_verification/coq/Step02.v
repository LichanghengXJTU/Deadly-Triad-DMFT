From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (eta_w : R) (N B : nat) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition Step02_cpi (eta_pi : R) (M B : nat) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition Step02_ceta (eta_f : R) (M B : nat) : R :=
  eta_f / (INR B * sqrt (INR M)).

Definition Step02_feta (M : nat) (eta : Vec) (v : Vec) : R :=
  1 + dot M eta v / sqrt (INR M).

Definition Step02_Feta
    (M : nat) (eta : Vec) (gamma : R)
    (i_n rho Fnext : nat -> R) (psi : nat -> Vec)
    (sb : nat -> nat) (b : nat) : R :=
  i_n b + gamma * rho b * Step02_feta M eta (psi (sb b)) - Fnext b.

Lemma Step02_dot_scaled_force :
  forall (N B : nat) (cw : R) (u : Vec) (phi : nat -> Vec)
         (a : nat -> R) (sb : nat -> nat),
    dot N u (fun j => cw * sumN B (fun b => a b * phi (sb b) j)) =
    cw * sumN B (fun b => a b * dot N u (phi (sb b))).
Proof.
  intros N B cw u phi a sb.
  unfold dot.
  transitivity (sumN N (fun j =>
      cw * (u j * sumN B (fun b => a b * phi (sb b) j)))).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite sumN_scale_l.
  assert (Hinner :
      sumN N (fun j => u j * sumN B (fun b => a b * phi (sb b) j)) =
      sumN N (fun j => sumN B (fun b => u j * (a b * phi (sb b) j)))).
  { apply sumN_ext; intros j Hj.
    symmetry.
    apply sumN_scale_l.
  }
  rewrite Hinner.
  rewrite sumN_comm.
  assert (Hfactor :
      sumN B (fun b => sumN N (fun j => u j * (a b * phi (sb b) j))) =
      sumN B (fun b => a b * sumN N (fun j => u j * phi (sb b) j))).
  { apply sumN_ext; intros b Hb.
    transitivity (sumN N (fun j => (u j * phi (sb b) j) * a b)).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite sumN_scale_r.
    ring.
  }
  rewrite Hfactor.
  reflexivity.
Qed.

Lemma Step02_dot_sub_scale :
  forall (M : nat) (alpha : R) (u x y : Vec),
    dot M u (fun j => alpha * (x j - y j)) =
    alpha * (dot M u x - dot M u y).
Proof.
  intros M alpha u x y.
  unfold dot.
  transitivity (sumN M (fun j => alpha * (u j * x j - u j * y j))).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite sumN_scale_l, sumN_minus.
  reflexivity.
Qed.

Theorem v0183_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat) (HN : 0 < INR N)
         (X : Param4)
         (gamma eta_w eta_pi eta_f eta_mu sig_pi : R)
         (phi psi : nat -> Vec)
         (w_R w_hat theta_pi_hat theta_mu_hat eta_hat : Vec)
         (s s_next : nat)
         (kc ka : nat -> R)
         (rho Delta Ract i_n Fnext : nat -> R)
         (sb sn : nat -> nat),
  dirac_eval s (fun y1 =>
      dirac_eval s_next (fun y2 =>
        dot N (p4_w X) (phi y1) + dot N w_R (phi y2))) =
    dot N (p4_w X) (phi s) + dot N w_R (phi s_next)
  /\
  (proj_V N phi w_R s + gamma * proj_V N phi (p4_w X) s_next -
       proj_V N phi (p4_w X) s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - p4_w X j) (phi s) +
        gamma * dot N (p4_w X) (phi s_next)))
  /\
  (dot N w_hat (fun j =>
      Step02_cw eta_w N B *
      sumN B (fun b => (kc b * rho b * Delta b) * phi (sb b) j)) =
    Step02_cw eta_w N B *
      sumN B (fun b => (kc b * rho b * Delta b) *
        dot N w_hat (phi (sb b))))
  /\
  (dot M theta_pi_hat (fun j =>
      Step02_cpi eta_pi M B *
      sumN B (fun b =>
        (ka b * force_pi sig_pi (rho b) (Delta b) (Ract b)) * psi (sb b) j)) =
    Step02_cpi eta_pi M B *
      sumN B (fun b =>
        (ka b * force_pi sig_pi (rho b) (Delta b) (Ract b)) *
        dot M theta_pi_hat (psi (sb b))))
  /\
  (dot M eta_hat (fun j =>
      Step02_ceta eta_f M B *
      sumN B (fun b =>
        Step02_Feta M (p4_aux X) gamma i_n rho Fnext psi sb b * psi (sn b) j)) =
    Step02_ceta eta_f M B *
      sumN B (fun b =>
        Step02_Feta M (p4_aux X) gamma i_n rho Fnext psi sb b *
        dot M eta_hat (psi (sn b))))
  /\
  (dot M theta_mu_hat (fun j => eta_mu * (p4_pi X j - p4_mu X j)) =
    eta_mu * (dot M theta_mu_hat (p4_pi X) - dot M theta_mu_hat (p4_mu X))).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat s (fun _ : nat => s_next)
      (fun y1 y2 => dot N (p4_w X) (phi y1) + dot N w_R (phi y2))).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w X) w_R s s_next HN).
  - apply Step02_dot_scaled_force.
  - apply Step02_dot_scaled_force.
  - apply Step02_dot_scaled_force.
  - apply Step02_dot_sub_scale.
Qed.
