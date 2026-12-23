From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0240_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma eta_w eta_pi B sig_pi rho Delta R_act : R)
         (phi psi : nat -> Vec)
         (p : Param3)
         (w w_R : Vec) (s s_next : nat)
         (G : nat -> nat -> R) (next_state : nat -> nat),
      0 < INR N ->
      0 < INR M ->
      B <> 0 ->
      sig_pi <> 0 ->
      dirac_eval s (fun s1 => dirac_eval (next_state s1) (fun s2 => G s1 s2))
        = G s (next_state s) /\
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s) +
             gamma * dot N w (phi s_next))) /\
      (eta_w / (B * sqrt (INR N)) *
          (B * sumN N (fun j => phi s j * p_w p j))
        = eta_w / sqrt (INR N) *
            sumN N (fun j => phi s j * p_w p j)) /\
      (sumN N (fun j => rho * Delta * phi s j * p_w p j)
        = rho * Delta * sumN N (fun j => phi s j * p_w p j)) /\
      (eta_pi / (B * sqrt (INR M)) *
          sumN M (fun j =>
            force_pi sig_pi rho Delta R_act * (psi s j * p_pi p j))
        = eta_pi * (rho * Delta * R_act) /
            (B * sqrt (INR M) * sig_pi ^ 2) *
          sumN M (fun j => psi s j * p_pi p j)) /\
      (sumN N (fun j =>
          rho * Delta * phi s j * p_w p j +
          force_pi sig_pi rho Delta R_act * psi s j * p_pi p j +
          0 * p_mu p j)
        = sumN N (fun j => rho * Delta * phi s j * p_w p j) +
          sumN N (fun j =>
            force_pi sig_pi rho Delta R_act * psi s j * p_pi p j)) /\
      (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act).
Proof.
  intros N M gamma eta_w eta_pi B sig_pi rho Delta R_act phi psi p w w_R s s_next G next_state HN HM HB Hsig.
  assert (HsN : sqrt (INR N) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. exact HN. }
  assert (HsM : sqrt (INR M) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. exact HM. }
  assert (Hsig2 : sig_pi ^ 2 <> 0).
  { intro H0.
    assert (Hprod : sig_pi * sig_pi = 0).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) in H0 by ring. exact H0. }
    apply Rmult_integral in Hprod.
    destruct Hprod as [Hprod | Hprod]; exact (Hsig Hprod). }
  assert (HBN : B * sqrt (INR N) <> 0).
  { intro H0.
    apply Rmult_integral in H0.
    destruct H0 as [H0 | H0].
    - exact (HB H0).
    - exact (HsN H0). }
  assert (HBM : B * sqrt (INR M) <> 0).
  { intro H0.
    apply Rmult_integral in H0.
    destruct H0 as [H0 | H0].
    - exact (HB H0).
    - exact (HsM H0). }
  assert (HBM_sig : B * sqrt (INR M) * sig_pi ^ 2 <> 0).
  { intro H0.
    apply Rmult_integral in H0.
    destruct H0 as [H0 | H0].
    - exact (HBM H0).
    - exact (Hsig2 H0). }

  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - field; repeat split; try assumption.
  - transitivity (sumN N (fun j => (rho * Delta) * (phi s j * p_w p j))).
    + apply sumN_ext. intros j Hj. ring.
    + apply sumN_scale_l.
  - unfold force_pi.
    rewrite (sumN_scale_l M (rho * Delta * R_act / sig_pi ^ 2)
              (fun j => psi s j * p_pi p j)).
    field; repeat split; try assumption.
  - rewrite sumN_plus.
    rewrite sumN_plus.
    replace (sumN N (fun j => 0 * p_mu p j)) with 0
      by (rewrite (sumN_scale_l N 0 (fun j => p_mu p j)); ring).
    ring.
  - unfold force_pi.
    field; repeat split; try assumption.
Qed.
