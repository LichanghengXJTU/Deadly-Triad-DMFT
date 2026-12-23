From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0138_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
    (G : Y1 -> Y2 -> R)
    (N Mdim : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
    (s s_next : nat) (HN : 0 < INR N) (HM : 0 < INR Mdim)
    (etaw etapi etamu Bbatch sigpi : R)
    (kc ka rho Delta R_act thpin thmun phis psi : R)
    (HB : Bbatch <> 0) (Hsig : sigpi <> 0),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
     G t1 (t2 t1))
  /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
  /\ (etaw / (Bbatch * sqrt (INR N)) * kc * rho * Delta * phis =
        etaw * kc * rho * Delta * phis / (Bbatch * sqrt (INR N)))
  /\ (etapi / (Bbatch * sqrt (INR Mdim)) * ka *
        (force_pi sigpi rho Delta R_act) * psi =
        etapi * ka * rho * Delta * R_act * psi /
        (Bbatch * sqrt (INR Mdim) * sigpi ^ 2))
  /\ (etamu * (thpin - thmun) = etamu * thpin - etamu * thmun).
Proof.
  intros.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HN_sqrt : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HN).
    assert (HprodN : Bbatch * sqrt (INR N) <> 0).
    { intro H0; apply Rmult_integral in H0; destruct H0 as [HB0 | HN0].
      - exact (HB HB0).
      - exact (HN_sqrt HN0). }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (HM_sqrt : sqrt (INR Mdim) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
    assert (HprodM : Bbatch * sqrt (INR Mdim) <> 0).
    { intro H0; apply Rmult_integral in H0; destruct H0 as [HB0 | HM0].
      - exact (HB HB0).
      - exact (HM_sqrt HM0). }
    assert (Hsig2 : sigpi ^ 2 <> 0).
    { intro H0.
      replace (sigpi ^ 2) with (sigpi * sigpi) in H0 by ring.
      apply Rmult_integral in H0; destruct H0 as [H0 | H0]; exact (Hsig H0). }
    assert (HprodM2 : Bbatch * sqrt (INR Mdim) * sigpi ^ 2 <> 0).
    { intro H0; apply Rmult_integral in H0; destruct H0 as [H0 | H0].
      - exact (HprodM H0).
      - exact (Hsig2 H0). }
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - ring.
Qed.
