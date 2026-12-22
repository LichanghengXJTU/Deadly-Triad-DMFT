From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_f_eta (M : nat) (eta : Vec) (psi : nat -> Vec) (s : nat) : R :=
  1 + dot M eta (psi s) / sqrt (INR M).

Definition step02_m_pi (M : nat) (theta_pi : Vec) (psi : nat -> Vec) (s : nat) : R :=
  dot M theta_pi (psi s) / sqrt (INR M).

Definition step02_m_mu (M : nat) (b_mu : R) (theta_mu : Vec) (psi : nat -> Vec) (s : nat) : R :=
  b_mu + dot M theta_mu (psi s) / sqrt (INR M).

Definition step02_c_w (B_r eta_w : R) (N : nat) : R :=
  eta_w / (B_r * sqrt (INR N)).

Definition step02_c_pi (B_r eta_pi : R) (M : nat) : R :=
  eta_pi / (B_r * sqrt (INR M)).

Definition step02_c_eta (B_r eta_eta : R) (M : nat) : R :=
  eta_eta / (B_r * sqrt (INR M)).

Theorem v0037_step02_dirac_embedding_and_td_decomp :
  forall (N M Bn : nat)
         (gamma eta_w eta_pi eta_eta b_mu sig_mu sig_pi B_r : R)
         (p : Param4) (w_R : Vec) (phi psi : nat -> Vec)
         (state next_state : nat -> nat)
         (rho delta_b i_rew xi : nat -> R)
         (s s_next j : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    (dirac_eval s
       (fun y1 : nat =>
          dirac_eval s_next
            (fun y2 : nat =>
               dot N (p4_w p) (phi y2) + gamma * dot N (p4_w p) (phi y1)))
     = dot N (p4_w p) (phi s_next) + gamma * dot N (p4_w p) (phi s)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next -
       proj_V N phi (p4_w p) s =
     / sqrt (INR N) *
       (dot N (fun k : nat => w_R k - p4_w p k) (phi s) +
        gamma * dot N (p4_w p) (phi s_next))) /\
    (sumN Bn
       (fun b : nat =>
          step02_c_w B_r eta_w N * rho b *
          step02_f_eta M (p4_aux p) psi (state b) *
          delta_b b * phi (state b) j)
     = step02_c_w B_r eta_w N *
       sumN Bn
         (fun b : nat =>
            rho b * step02_f_eta M (p4_aux p) psi (state b) *
            delta_b b * phi (state b) j)) /\
    (sumN Bn
       (fun b : nat =>
          step02_c_pi B_r eta_pi M *
          force_pi sig_pi (rho b) (delta_b b)
            (step02_m_mu M b_mu (p4_mu p) psi (state b) +
             sig_mu * xi b - step02_m_pi M (p4_pi p) psi (state b)) *
          psi (state b) j)
     = step02_c_pi B_r eta_pi M *
       sumN Bn
         (fun b : nat =>
            force_pi sig_pi (rho b) (delta_b b)
              (step02_m_mu M b_mu (p4_mu p) psi (state b) +
               sig_mu * xi b - step02_m_pi M (p4_pi p) psi (state b)) *
            psi (state b) j)) /\
    (sumN Bn
       (fun b : nat =>
          step02_c_eta B_r eta_eta M *
          (i_rew b + gamma * rho b *
             step02_f_eta M (p4_aux p) psi (state b) -
           step02_f_eta M (p4_aux p) psi (next_state b)) *
          psi (next_state b) j)
     = step02_c_eta B_r eta_eta M *
       sumN Bn
         (fun b : nat =>
            (i_rew b + gamma * rho b *
               step02_f_eta M (p4_aux p) psi (state b) -
             step02_f_eta M (p4_aux p) psi (next_state b)) *
            psi (next_state b) j)).
Proof.
  intros N M Bn gamma eta_w eta_pi eta_eta b_mu sig_mu sig_pi B_r
         p w_R phi psi state next_state rho delta_b i_rew xi s s_next j
         HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination (Y1 := nat) (Y2 := nat)
      s (fun _ : nat => s_next)
      (fun y1 y2 : nat =>
         dot N (p4_w p) (phi y2) + gamma * dot N (p4_w p) (phi y1))).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_R s s_next HN).
  - rewrite <- (sumN_scale_l Bn (step02_c_w B_r eta_w N)
       (fun b : nat =>
          rho b * step02_f_eta M (p4_aux p) psi (state b) *
          delta_b b * phi (state b) j)).
    apply sumN_ext.
    intros b Hb.
    ring.
  - rewrite <- (sumN_scale_l Bn (step02_c_pi B_r eta_pi M)
       (fun b : nat =>
          force_pi sig_pi (rho b) (delta_b b)
            (step02_m_mu M b_mu (p4_mu p) psi (state b) +
             sig_mu * xi b - step02_m_pi M (p4_pi p) psi (state b)) *
          psi (state b) j)).
    apply sumN_ext.
    intros b Hb.
    ring.
  - rewrite <- (sumN_scale_l Bn (step02_c_eta B_r eta_eta M)
       (fun b : nat =>
          (i_rew b + gamma * rho b *
             step02_f_eta M (p4_aux p) psi (state b) -
           step02_f_eta M (p4_aux p) psi (next_state b)) *
          psi (next_state b) j)).
    apply sumN_ext.
    intros b Hb.
    ring.
Qed.
