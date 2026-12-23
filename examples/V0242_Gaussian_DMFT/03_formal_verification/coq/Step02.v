From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0242_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (sig_pi rho Delta R_act f_star : R)
         (eta_w eta_pi Bbatch : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((sqrt Bbatch * (eta_w / (Bbatch * sqrt (INR N)))) * (rho * Delta * dot N (phi s) (phi s))
      + (eta_pi / (Bbatch * sqrt (INR M))) * (f_star * force_pi sig_pi rho Delta R_act)
     =
     eta_w * rho * Delta * dot N (phi s) (phi s) / (sqrt Bbatch * sqrt (INR N))
      + eta_pi * f_star * rho * Delta * R_act / (Bbatch * sqrt (INR M) * sig_pi ^ 2)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next sig_pi rho Delta R_act f_star eta_w eta_pi Bbatch HN HM HB Hs.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (sb := sqrt Bbatch).
    assert (Hsb_sq : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    rewrite <- Hsb_sq.
    unfold force_pi.
    assert (Hsb0 : sb <> 0) by (unfold sb; apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hsbb0 : sb * sb <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0]; contradiction. }
    assert (HSN : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HSM : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HSP : sig_pi <> 0) by lra.
    assert (HSP2pos : 0 < sig_pi ^ 2) by nra.
    assert (HSP2 : sig_pi ^ 2 <> 0) by lra.
    assert (HprodN : sb * sqrt (INR N) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0]; contradiction. }
    assert (HprodM : sb * sqrt (INR M) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0]; contradiction. }
    assert (HprodBN : (sb * sb) * sqrt (INR N) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0]; contradiction. }
    assert (HprodBM : (sb * sb) * sqrt (INR M) <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0]; contradiction. }
    assert (HprodBMsp : (sb * sb) * sqrt (INR M) * sig_pi ^ 2 <> 0).
    { intro H; apply Rmult_integral in H; destruct H as [H0|H0].
      - exact (HprodBM H0).
      - exact (HSP2 H0). }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (intro H; apply Rmult_integral in H; destruct H as [H0|H0]; contradiction).
Qed.
