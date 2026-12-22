From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_c_w (eta_w Bbatch : R) (N : nat) : R :=
  eta_w / (Bbatch * sqrt (INR N)).

Definition Step02_c_pi (eta_pi Bbatch : R) (M : nat) : R :=
  eta_pi / (Bbatch * sqrt (INR M)).

Definition Step02_m_pi (M : nat) (theta_pi psi_s : Vec) : R :=
  dot M theta_pi psi_s / sqrt (INR M).

Definition Step02_m_mu (M : nat) (b_mu : R) (theta_mu psi_s : Vec) : R :=
  b_mu + dot M theta_mu psi_s / sqrt (INR M).

Definition Step02_F_w (kc rho Delta : R) (phi_s : Vec) : Vec :=
  fun j => kc * rho * Delta * phi_s j.

Definition Step02_F_pi (sig_pi rho Delta Ract : R) (psi_s : Vec) : Vec :=
  fun j => force_pi sig_pi rho Delta Ract * psi_s j.

Definition Step02_F_mu : Vec := fun _ => 0.

Theorem v0052_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma eta_w eta_pi b_mu sig_pi Bbatch kc rho Delta Ract : R)
         (phi psi : nat -> Vec) (p : Param3) (w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
    /\ (proj_V N phi w_R s + gamma * proj_V N phi (p_w p) s_next - proj_V N phi (p_w p) s =
        / sqrt (INR N) *
          (dot N (fun j => w_R j - (p_w p) j) (phi s) +
           gamma * dot N (p_w p) (phi s_next)))
    /\ (Step02_m_mu M b_mu (p_mu p) (psi s) - Step02_m_pi M (p_pi p) (psi s) =
        b_mu + dot M (fun j => (p_mu p) j - (p_pi p) j) (psi s) / sqrt (INR M))
    /\ (Step02_c_w eta_w Bbatch N *
          dot N (Step02_F_w kc rho Delta (phi s)) (phi s) =
        eta_w * kc * rho * Delta / (Bbatch * sqrt (INR N)) *
          dot N (phi s) (phi s))
    /\ (Step02_c_pi eta_pi Bbatch M *
          dot M (Step02_F_pi sig_pi rho Delta Ract (psi s)) (psi s) =
        eta_pi * force_pi sig_pi rho Delta Ract / (Bbatch * sqrt (INR M)) *
          dot M (psi s) (psi s))
    /\ (dot M Step02_F_mu (psi s) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi b_mu sig_pi Bbatch kc rho Delta Ract phi psi p w_R s s_next HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - assert (Hdotdiff :
      dot M (fun j => (p_mu p) j - (p_pi p) j) (psi s) =
      dot M (p_mu p) (psi s) - dot M (p_pi p) (psi s)).
    { unfold dot.
      rewrite <- sumN_minus.
      apply sumN_ext; intros i Hi; apply Rmult_minus_distr_r. }
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HM0 : INR M <> 0) by lra.
    unfold Step02_m_mu, Step02_m_pi.
    rewrite Hdotdiff.
    field; repeat split; try assumption; try lra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - assert (Hdotw :
      dot N (Step02_F_w kc rho Delta (phi s)) (phi s) =
      kc * rho * Delta * dot N (phi s) (phi s)).
    { unfold dot.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros i Hi; unfold Step02_F_w; apply Rmult_assoc. }
    assert (HB0w : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    rewrite Hdotw.
    unfold Step02_c_w.
    field; repeat split; try assumption; try lra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HN]).
  - assert (Hdotpi :
      dot M (Step02_F_pi sig_pi rho Delta Ract (psi s)) (psi s) =
      force_pi sig_pi rho Delta Ract * dot M (psi s) (psi s)).
    { unfold dot.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros i Hi; unfold Step02_F_pi; apply Rmult_assoc. }
    assert (HB0p : Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsMp : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    rewrite Hdotpi.
    unfold Step02_c_pi.
    field; repeat split; try assumption; try lra; try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HM]).
  - unfold dot, Step02_F_mu.
    transitivity (sumN M (fun _ => 0)).
    + apply sumN_ext; intros i Hi; apply Rmult_0_l.
    + apply sumN_zero.
Qed.
