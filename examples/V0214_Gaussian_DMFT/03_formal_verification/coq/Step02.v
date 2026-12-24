From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* Condition on the sampled batch. Critic learned, actor learned, sampling i. *)
Theorem v0214_step02_dirac_embedding_and_td_decomp :
  forall (Fields : Type) (target : Fields) (update : Fields -> Param4)
    (test : Fields -> Param4 -> R)
    (N M B j a : nat) (s s_next : nat -> nat) (phi psi : nat -> Vec)
    (w theta_pi theta_mu : Vec) (sampleReward rho R_act : Vec)
    (gamma sig_pi eta_w eta_pi eta_mu lam b_mu b_pi : R)
    (eta : Vec) (eta_f : R)
    (p_zero : Vec)
    (q_mu : Vec),
    (dirac_eval target (fun y => dirac_eval (update y) (fun z => test y z)) =
      test target (update target)) /\
    ((sampleReward a + gamma * proj_V N phi w (s_next a) - proj_V N phi w (s a)) =
      sampleReward a + (gamma * dot N w (phi (s_next a)) - dot N w (phi (s a))) / sqrt (INR N)) /\
    ((b_mu + dot M theta_mu (psi (s a)) / sqrt (INR M)) -
      (b_pi + dot M theta_pi (psi (s a)) / sqrt (INR M)) =
      b_mu - b_pi + (dot M theta_mu (psi (s a)) - dot M theta_pi (psi (s a))) / sqrt (INR M)) /\
    (theta_mu j + eta_mu * (theta_pi j - theta_mu j) =
      eta_mu * theta_pi j + (1 - eta_mu) * theta_mu j) /\
    (theta_pi j - eta_pi * lam * (theta_pi j - theta_mu j) =
      (1 - eta_pi * lam) * theta_pi j + eta_pi * lam * theta_mu j) /\
    ((eta_w / ((INR B) * sqrt (INR N))) * sumN B (fun b =>
      (1 + dot M eta (psi (s b)) / sqrt (INR M)) * force_w (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j) =
      sumN B (fun b => (eta_w / ((INR B) * sqrt (INR N))) * (1 + dot M eta (psi (s b)) / sqrt (INR M)) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j)) /\
    ((eta_pi / ((INR B) * sqrt (INR M))) * sumN B (fun b =>
      (1 + dot M eta (psi (s b)) / sqrt (INR M)) * force_pi sig_pi (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) (R_act b) * psi (s b) j) =
      sumN B (fun b => (eta_pi / ((INR B) * sqrt (INR M))) * (1 + dot M eta (psi (s b)) / sqrt (INR M)) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) *
        R_act b / sig_pi ^ 2 * psi (s b) j)) /\
    ((eta_f / ((INR B) * sqrt (INR M))) * sumN B (fun b =>
      (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b *
        (1 + dot M eta (psi (s b)) / sqrt (INR M)) -
        (1 + dot M eta (psi (s_next b)) / sqrt (INR M))) * psi (s_next b) j) =
      sumN B (fun b => (eta_f / ((INR B) * sqrt (INR M))) *
        (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b - 1 +
          (gamma * rho b * dot M eta (psi (s b)) - dot M eta (psi (s_next b))) / sqrt (INR M)) *
        psi (s_next b) j)).
Proof.
  intros.
  split.
  { exact (eq06_dirac_embedding_elimination target update test). }
  split.
  { unfold proj_V, Rdiv; ring. }
  split.
  { unfold Rdiv; ring. }
  split.
  { unfold Rdiv; ring. }
  split.
  { unfold Rdiv; ring. }
  split.
  { rewrite <- sumN_scale_l. apply sumN_ext. intros b _. unfold force_w, Rdiv; ring. }
  split.
  { rewrite <- sumN_scale_l. apply sumN_ext. intros b _. unfold force_pi, Rdiv; ring. }
  { rewrite <- sumN_scale_l. apply sumN_ext. intros b _. unfold Rdiv; ring. }
Qed.
