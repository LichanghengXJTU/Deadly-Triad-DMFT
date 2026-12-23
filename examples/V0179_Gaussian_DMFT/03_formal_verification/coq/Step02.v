From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0179_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma x etaw etapi etamu sig_pi theta_pi theta_mu : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (w_next pi_next mu_next : R)
         (Hfun : R -> R -> R -> R)
         (rho_b Delta_b Ract_b phib psib : nat -> R),
    0 < INR N ->
    (dirac_eval w_next
       (fun wX : R =>
          dirac_eval pi_next
            (fun piX : R =>
               dirac_eval mu_next
                 (fun muX : R => Hfun wX piX muX)))
       = Hfun w_next pi_next mu_next)
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j : nat => w_R j - w j) (phi s)
          + gamma * dot N w (phi s_next)))
    /\
    (sumN B
       (fun b : nat =>
          (etaw / (INR B * sqrt (INR N))) * (1 + x / 2) *
            (rho_b b * Delta_b b * phib b)
          + (etapi / (INR B * sqrt (INR M))) *
              (force_pi sig_pi (rho_b b) (Delta_b b) (Ract_b b)
               * psib b))
       + etamu * (theta_pi - theta_mu)
       =
     (etaw / (INR B * sqrt (INR N))) * (1 + x / 2) *
       sumN B (fun b : nat => rho_b b * Delta_b b * phib b)
     + (etapi / (INR B * sqrt (INR M))) *
       sumN B
         (fun b : nat =>
            force_pi sig_pi (rho_b b) (Delta_b b) (Ract_b b)
            * psib b)
     + etamu * (theta_pi - theta_mu)).
Proof.
  intros N M B gamma x etaw etapi etamu sig_pi theta_pi theta_mu
         phi w w_R s s_next w_next pi_next mu_next Hfun
         rho_b Delta_b Ract_b phib psib HN.
  repeat match goal with |- _ /\ _ => split end.
  - transitivity
      (dirac_eval mu_next (fun muX : R => Hfun w_next pi_next muX)).
    + exact (eq06_dirac_embedding_elimination w_next
               (fun _ : R => pi_next)
               (fun wX piX =>
                  dirac_eval mu_next
                    (fun muX : R => Hfun wX piX muX))).
    + unfold dirac_eval. reflexivity.
  - exact (eq03_v0001_td_residual_decomp
             N gamma phi w w_R s s_next HN).
  - rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    reflexivity.
Qed.
