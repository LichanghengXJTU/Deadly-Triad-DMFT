From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0043_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi psi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (P : Param3)
         (B_r eta_w eta_pi rho Delta R_act sig_pi k0 : R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                          gamma * dot N w (phi s_next))) /\
    (B_r * (eta_w / (B_r * sqrt (INR N))) * (rho * Delta * dot N (p_w P) (phi s)) +
     B_r * (eta_pi / (B_r * sqrt (INR M))) * (k0 * force_pi sig_pi rho Delta R_act * dot M (p_pi P) (psi s)) =
     sqrt B_r * (eta_w / (B_r * sqrt (INR N))) * sqrt B_r * (rho * Delta * dot N (p_w P) (phi s)) +
     (eta_pi / sqrt (INR M)) * (k0 * force_pi sig_pi rho Delta R_act * dot M (p_pi P) (psi s))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi psi w w_R s s_next P
         B_r eta_w eta_pi rho Delta R_act sig_pi k0 HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsB : sqrt B_r * sqrt B_r = B_r).
    { apply sqrt_sqrt. lra. }
    assert (Hw :
      B_r * (eta_w / (B_r * sqrt (INR N))) * (rho * Delta * dot N (p_w P) (phi s)) =
      sqrt B_r * (eta_w / (B_r * sqrt (INR N))) * sqrt B_r * (rho * Delta * dot N (p_w P) (phi s))).
    { rewrite (Rmult_assoc (sqrt B_r) (eta_w / (B_r * sqrt (INR N))) (sqrt B_r)).
      rewrite (Rmult_comm (eta_w / (B_r * sqrt (INR N))) (sqrt B_r)).
      rewrite <- (Rmult_assoc (sqrt B_r) (sqrt B_r) (eta_w / (B_r * sqrt (INR N)))).
      rewrite HsB.
      reflexivity. }
    assert (HMpos : 0 < sqrt (INR M)).
    { apply sqrt_lt_R0. exact HM. }
    assert (HM_nz : sqrt (INR M) <> 0).
    { apply Rgt_not_eq. lra. }
    assert (HB_nz : B_r <> 0).
    { apply Rgt_not_eq. lra. }
    assert (HBM_nz : B_r * sqrt (INR M) <> 0).
    { intro Hzero. destruct (Rmult_integral _ _ Hzero) as [Hleft | Hright]; lra. }
    assert (Hpi :
      B_r * (eta_pi / (B_r * sqrt (INR M))) * (k0 * force_pi sig_pi rho Delta R_act * dot M (p_pi P) (psi s)) =
      (eta_pi / sqrt (INR M)) * (k0 * force_pi sig_pi rho Delta R_act * dot M (p_pi P) (psi s))).
    { field.
      repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra). }
    rewrite Hw, Hpi.
    reflexivity.
Qed.
