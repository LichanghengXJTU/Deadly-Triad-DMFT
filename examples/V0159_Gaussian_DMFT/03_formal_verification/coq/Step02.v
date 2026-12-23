From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0159_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (gamma etaw etapi etamu sig_pi : R)
         (w w_R : Vec) (phi psi : nat -> Vec)
         (s s_next j : nat)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R)
         (k_c rho Delta R_act : nat -> R)
         (theta_pi_n theta_mu_n : R),
    0 < INR N ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = / sqrt (INR N) * (dot N (fun j0 => w_R j0 - w j0) (phi s) + gamma * dot N w (phi s_next)))
    /\ (sumN Bbatch (fun b =>
           (etaw / (INR Bbatch * sqrt (INR N))) * k_c b * rho b * Delta b * phi b j)
        = (etaw / (INR Bbatch * sqrt (INR N))) *
          sumN Bbatch (fun b => k_c b * rho b * Delta b * phi b j))
    /\ (sumN Bbatch (fun b =>
           (etapi / (INR Bbatch * sqrt (INR M))) * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi b j)
        = (etapi / (INR Bbatch * sqrt (INR M))) *
          sumN Bbatch (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * psi b j))
    /\ (etamu * (theta_pi_n - theta_mu_n) = etamu * theta_pi_n - etamu * theta_mu_n).
Proof.
  intros N M Bbatch gamma etaw etapi etamu sig_pi w w_R phi psi s s_next j t1 t2 G k_c rho Delta R_act theta_pi_n theta_mu_n HN.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination nat nat t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hstep : forall c : R,
        sumN Bbatch (fun b => c * k_c b * rho b * Delta b * phi b j)
        = c * sumN Bbatch (fun b => k_c b * rho b * Delta b * phi b j)).
    { intro c.
      transitivity (sumN Bbatch (fun b => c * (k_c b * rho b * Delta b * phi b j))).
      + apply sumN_ext.
        intros b Hb.
        ring.
      + exact (sumN_scale_l Bbatch c (fun b => k_c b * rho b * Delta b * phi b j)). }
    exact (Hstep (etaw / (INR Bbatch * sqrt (INR N)))).
  - assert (Hstep : forall c : R,
        sumN Bbatch (fun b => c * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi b j)
        = c * sumN Bbatch (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * psi b j)).
    { intro c.
      transitivity (sumN Bbatch (fun b => c * (force_pi sig_pi (rho b) (Delta b) (R_act b) * psi b j))).
      + apply sumN_ext.
        intros b Hb.
        exact (Rmult_assoc c (force_pi sig_pi (rho b) (Delta b) (R_act b)) (psi b j)).
      + exact (sumN_scale_l Bbatch c (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b) * psi b j)). }
    exact (Hstep (etapi / (INR Bbatch * sqrt (INR M)))).
  - ring.
Qed.
