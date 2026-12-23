From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0139_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma etaw etapi etamu Bbatch sig_pi kc ka rho Delta Ract phi_scalar psi_scalar : R)
         (phi : nat -> Vec) (w w_R theta_pi theta_mu : Vec)
         (s s_next t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) +
           gamma * dot N w (phi s_next)))
    /\ ((etaw / (Bbatch * sqrt (INR N))) *
          (Bbatch * (kc * rho * Delta * phi_scalar)) +
        (etapi / (Bbatch * sqrt (INR M))) *
          (Bbatch * (ka * force_pi sig_pi rho Delta Ract * psi_scalar)) =
        (etaw / sqrt (Bbatch * INR N)) * sqrt Bbatch *
          (kc * rho * Delta * phi_scalar) +
        (etapi / sqrt (Bbatch * INR M)) * sqrt Bbatch *
          (ka * force_pi sig_pi rho Delta Ract * psi_scalar))
    /\ (sumN N (fun j => etamu * (theta_pi j - theta_mu j)) =
        etamu * (sumN N theta_pi - sumN N theta_mu)).
Proof.
  intros N M gamma etaw etapi etamu Bbatch sig_pi kc ka rho Delta Ract
         phi_scalar psi_scalar phi w w_R theta_pi theta_mu s s_next t1 t2 G
         HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    assert (HsBN : sqrt (Bbatch * INR N) = sqrt Bbatch * sqrt (INR N))
      by (apply sqrt_mult; lra).
    assert (HsBM : sqrt (Bbatch * INR M) = sqrt Bbatch * sqrt (INR M))
      by (apply sqrt_mult; lra).
    rewrite HsBN, HsBM.
    assert (HsBpos : 0 < sqrt Bbatch) by (apply sqrt_lt_R0; lra).
    assert (HsNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - rewrite sumN_scale_l, sumN_minus. reflexivity.
Qed.
