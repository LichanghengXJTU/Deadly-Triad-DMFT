From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0185_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma sig_pi eta_w eta_pi : R)
         (phi psi : nat -> Vec)
         (w w_R : Vec)
         (s s_next : nat)
         (st : nat -> nat)
         (fstar k0 rho Delta R_act : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    (dirac_eval s
       (fun s0 : nat =>
          dirac_eval w (fun w0 : Vec => dot N w0 (phi s0)))
     = dot N w (phi s)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j : nat => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (forall j : nat,
       (eta_w / (sqrt (INR B) * sqrt (INR N)) -
        sqrt (INR B) * (eta_w / (INR B * sqrt (INR N)))) +
       (eta_w *
        sumN B (fun b : nat => fstar b * rho b * Delta b * phi (st b) j) /
        (INR B * sqrt (INR N)) -
        (eta_w / (INR B * sqrt (INR N))) *
        sumN B (fun b : nat => fstar b * rho b * Delta b * phi (st b) j)) +
       (eta_pi *
        sumN B (fun b : nat =>
          k0 b * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi (st b) j) /
        (INR B * sqrt (INR M)) -
        (eta_pi / (INR B * sqrt (INR M))) *
        sumN B (fun b : nat =>
          k0 b * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi (st b) j))
       = 0).
Proof.
  intros N M B gamma sig_pi eta_w eta_pi phi psi w w_R s s_next st
         fstar k0 rho Delta R_act HN HM HB Hsig.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination nat Vec s
             (fun _ : nat => w)
             (fun (s0 : nat) (w0 : Vec) => dot N w0 (phi s0))).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros j.
    assert (Hcancel : forall (c den X : R),
      c * X / den - (c / den) * X = 0).
    { intros c den X; unfold Rdiv; ring. }
    set (sB := sqrt (INR B)).
    set (sN := sqrt (INR N)).
    set (sM := sqrt (INR M)).
    assert (HsB2 : sB * sB = INR B) by (subst sB; apply sqrt_sqrt; lra).
    assert (HsB_pos : 0 < sB) by (subst sB; apply sqrt_lt_R0; lra).
    assert (HsN_pos : 0 < sN) by (subst sN; apply sqrt_lt_R0; lra).
    assert (HsB_nz : sB <> 0) by (apply Rgt_not_eq; exact HsB_pos).
    assert (HsN_nz : sN <> 0) by (apply Rgt_not_eq; exact HsN_pos).
    assert (HsB2_nz : sB * sB <> 0).
    { intro H0.
      apply Rmult_integral in H0.
      destruct H0 as [H0a | H0b]; [exact (HsB_nz H0a) | exact (HsB_nz H0b)]. }
    assert (HsBsN_nz : sB * sN <> 0).
    { intro H0.
      apply Rmult_integral in H0.
      destruct H0 as [H0a | H0b]; [exact (HsB_nz H0a) | exact (HsN_nz H0b)]. }
    assert (HsB2sN_nz : (sB * sB) * sN <> 0).
    { intro H0.
      apply Rmult_integral in H0.
      destruct H0 as [H0a | H0b]; [exact (HsB2_nz H0a) | exact (HsN_nz H0b)]. }
    assert (HE1 : eta_w / (sB * sN) - sB * (eta_w / (INR B * sN)) = 0).
    {
      rewrite <- HsB2.
      field; repeat split;
        try exact HsB_nz;
        try exact HsN_nz;
        try exact HsB2_nz;
        try exact HsBsN_nz;
        try exact HsB2sN_nz.
    }
    rewrite HE1.
    rewrite (Hcancel eta_w (INR B * sN)
      (sumN B (fun b : nat => fstar b * rho b * Delta b * phi (st b) j))).
    rewrite (Hcancel eta_pi (INR B * sM)
      (sumN B (fun b : nat =>
        k0 b * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi (st b) j))).
    ring.
Qed.
