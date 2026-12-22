From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0094_step02_dirac_embedding_and_td_decomp :
  forall (N B : nat)
         (gamma sig_pi rho Delta R_act : R)
         (c_w c_pi kappa_w kappa_pi : R)
         (phi : nat -> Vec) (w w_R Fvec : Vec) (P : Param3)
         (s s_next : nat) (Fbw Fbpi : nat -> R),
    0 < INR N ->
    0 < INR B ->
    sig_pi <> 0 ->
    kappa_w = sqrt (INR B) * c_w ->
    kappa_pi = sqrt (INR B) * c_pi ->
    (dirac_eval s
       (fun s1 : nat =>
          dirac_eval s_next
            (fun s2 : nat =>
               proj_V N phi w_R s1 + gamma * proj_V N phi w s2))
     = proj_V N phi w_R s + gamma * proj_V N phi w s_next) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (dot N (fun j => p_w P j + c_w * Fvec j) (phi s) =
     dot N (p_w P) (phi s) + c_w * dot N Fvec (phi s)) /\
    (c_w * sumN B Fbw =
     kappa_w * (1 / sqrt (INR B)) * sumN B Fbw) /\
    (c_pi * sumN B Fbpi =
     kappa_pi * (1 / sqrt (INR B)) * sumN B Fbpi) /\
    (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 =
     rho * Delta * R_act).
Proof.
  intros N B gamma sig_pi rho Delta R_act
         c_w c_pi kappa_w kappa_pi phi w w_R Fvec P s s_next Fbw Fbpi
         HN HB Hsig Hkw Hkpi.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination nat nat s
             (fun _ : nat => s_next)
             (fun s1 s2 : nat =>
                proj_V N phi w_R s1 + gamma * proj_V N phi w s2)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold dot.
    rewrite <- sumN_scale_l.
    rewrite <- sumN_plus.
    apply sumN_ext.
    intros j Hj.
    ring.
  - rewrite Hkw.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - rewrite Hkpi.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (Hsq_nz : sig_pi ^ 2 <> 0) by (intro Hzero; apply Hsig; nra).
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra.
Qed.
