From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0143_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat)
         (gamma eta_w eta_pi sig_pi eta_mu : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (HN : 0 < INR N)
         (k_c k_a : R)
         (rho Delta : nat -> R)
         (phi_scalar psi_scalar : R)
         (R_act : nat -> R)
         (c_w c_pi : R)
         (Hcw : c_w = eta_w / (INR Bbatch * sqrt (INR N)))
         (Hcpi : c_pi = eta_pi / (INR Bbatch * sqrt (INR M)))
         (theta_pi_vec theta_mu_vec : Vec),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
     = G t1 (t2 t1))
  /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
  /\ (sumN Bbatch (fun b => c_w * (k_c * rho b * Delta b * phi_scalar))
      = (eta_w / (INR Bbatch * sqrt (INR N))) *
          sumN Bbatch (fun b => k_c * rho b * Delta b * phi_scalar))
  /\ (sumN Bbatch
        (fun b => c_pi * (k_a * psi_scalar *
                           force_pi sig_pi (rho b) (Delta b) (R_act b)))
      = (eta_pi / (INR Bbatch * sqrt (INR M))) *
          sumN Bbatch
            (fun b => k_a * psi_scalar *
                        force_pi sig_pi (rho b) (Delta b) (R_act b)))
  /\ (dot N
        (fun j => theta_mu_vec j + eta_mu * (theta_pi_vec j - theta_mu_vec j))
        (phi s)
      = (1 - eta_mu) * dot N theta_mu_vec (phi s)
        + eta_mu * dot N theta_pi_vec (phi s)).
Proof.
  intros.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite Hcw.
    apply sumN_scale_l.
  - rewrite Hcpi.
    apply sumN_scale_l.
  - unfold dot.
    rewrite <- (sumN_scale_l N (1 - eta_mu)
                  (fun j => theta_mu_vec j * (phi s) j)).
    rewrite <- (sumN_scale_l N eta_mu
                  (fun j => theta_pi_vec j * (phi s) j)).
    rewrite <- (sumN_plus N
                  (fun j => (1 - eta_mu) * (theta_mu_vec j * (phi s) j))
                  (fun j => eta_mu * (theta_pi_vec j * (phi s) j))).
    apply sumN_ext.
    intros j Hj.
    ring.
Qed.
