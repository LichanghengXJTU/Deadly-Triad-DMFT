From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0222_step02_dirac_embedding_and_td_decomp :
  forall (N Bbatch : nat)
         (P : Param3)
         (phi : nat -> Vec) (w_R : Vec)
         (s s_next : nat)
         (gamma a b sig_pi : R)
         (sig_pi_pos : 0 < sig_pi)
         (rho Delta Ract fstar : nat -> R)
         (HN : 0 < INR N),
    dirac_eval (p_w P 0%nat)
      (fun w' => dirac_eval (p_pi P 0%nat)
        (fun pi' => a * w' + b * pi' + p_mu P 0%nat))
      = a * p_w P 0%nat + b * p_pi P 0%nat + p_mu P 0%nat
    /\
    proj_V N phi w_R s + gamma * proj_V N phi (p_w P) s_next
      - proj_V N phi (p_w P) s
      = / sqrt (INR N) *
          (dot N (fun j => w_R j - p_w P j) (phi s) +
           gamma * dot N (p_w P) (phi s_next))
    /\
    sumN Bbatch (fun i => fstar i * force_pi sig_pi (rho i) (Delta i) (Ract i))
      = (1 / (sig_pi ^ 2)) *
          sumN Bbatch (fun i => fstar i * rho i * Delta i * Ract i).
Proof.
  intros N Bbatch P phi w_R s s_next gamma a b sig_pi sig_pi_pos rho Delta Ract fstar HN.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination R R
      (p_w P 0%nat)
      (fun _ : R => p_pi P 0%nat)
      (fun w' pi' => a * w' + b * pi' + p_mu P 0%nat)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p_w P) w_R s s_next HN).
  - rewrite <- sumN_scale_l.
    unfold force_pi.
    apply sumN_ext; intros i Hi.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra).
Qed.
