From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0199_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
          (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 : Y1 => dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) =
      G t1 (t2 t1)) /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
          (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j : nat => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next))) /\
  (forall (P : Param3) (B M N : nat)
          (eta_w eta_pi eta_mu lam sig_pi rho Delta R_act : R)
          (phi psi : Vec) (j : nat) (fw fpi : nat -> R),
      0 < INR B ->
      0 < INR N ->
      0 < INR M ->
      0 < sig_pi ->
      ((eta_w / (INR B * sqrt (INR N))) * rho * Delta * phi j =
       eta_w * rho * Delta * phi j / (INR B * sqrt (INR N))) /\
      ((eta_pi / (INR B * sqrt (INR M) * sig_pi ^ 2)) * rho * Delta * R_act * psi j =
       eta_pi * rho * Delta * R_act * psi j /
         (INR B * sqrt (INR M) * sig_pi ^ 2)) /\
      (eta_mu * (p_pi P j - p_mu P j) =
       eta_mu * p_pi P j - eta_mu * p_mu P j) /\
      (sumN B (fun b : nat => (eta_w / (INR B * sqrt (INR N))) * fw b) =
       (eta_w / (INR B * sqrt (INR N))) * sumN B fw) /\
      (sumN B (fun b : nat => (eta_pi / (INR B * sqrt (INR M) * sig_pi ^ 2)) * fpi b) =
       (eta_pi / (INR B * sqrt (INR M) * sig_pi ^ 2)) * sumN B fpi)).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros P B M N eta_w eta_pi eta_mu lam sig_pi rho Delta R_act phi psi j fw fpi HB HN HM Hsig.
    assert (HB0 : INR B <> 0) by (intro Hz; lra).
    assert (HSN : sqrt (INR N) <> 0).
    { intro Hz. assert (Htmp : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN). lra. }
    assert (HSM : sqrt (INR M) <> 0).
    { intro Hz. assert (Htmp : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM). lra. }
    assert (Hsig0 : sig_pi <> 0) by (intro Hz; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro Hz.
      assert (Hsqpos : 0 < sig_pi * sig_pi) by (apply Rmult_lt_0_compat; exact Hsig).
      replace (sig_pi ^ 2) with (sig_pi * sig_pi) in Hz by ring.
      lra. }
    assert (HBN : INR B * sqrt (INR N) <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [HzB | HzN].
      - lra.
      - exact (HSN HzN). }
    assert (HBM : INR B * sqrt (INR M) <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [HzB | HzM].
      - lra.
      - exact (HSM HzM). }
    assert (HBM_sig : INR B * sqrt (INR M) * sig_pi ^ 2 <> 0).
    { intro Hz. apply Rmult_integral in Hz. destruct Hz as [HzBM | Hzsig2].
      - exact (HBM HzBM).
      - exact (Hsig2 Hzsig2). }
    repeat match goal with
    | |- _ /\ _ => split
    end.
    + field; repeat split; try lra; try nra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra); try assumption.
    + field; repeat split; try lra; try nra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra); try assumption.
    + ring.
    + rewrite sumN_scale_l; reflexivity.
    + rewrite sumN_scale_l; reflexivity.
Qed.
