From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0110_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (HN : 0 < INR N) (HM : 0 < INR M)
         (Bbatch gamma eta_w eta_pi rho Delta R_act sig_pi fstar psi_s : R)
         (HB : 0 < Bbatch) (Hsig : 0 < sig_pi)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\ ((sqrt Bbatch * (eta_w / (Bbatch * sqrt (INR N)))) *
          (rho * Delta * proj_V N phi w s)
        + (eta_pi / (Bbatch * sqrt (INR M))) *
          (fstar * force_pi sig_pi rho Delta R_act * psi_s)
        =
        (eta_w / (sqrt Bbatch * sqrt (INR N))) *
          (rho * Delta * proj_V N phi w s)
        + (eta_pi / (Bbatch * sqrt (INR M))) *
          (fstar * (rho * Delta * R_act / (sig_pi ^ 2)) * psi_s)).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    set (sb := sqrt Bbatch).
    assert (Hsb_sq : sb * sb = Bbatch)
      by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb)
      by (unfold sb; apply sqrt_lt_R0; exact HB).
    assert (Hsn_pos : 0 < sqrt (INR N))
      by (apply sqrt_lt_R0; exact HN).
    assert (Hcoef : sb * (eta_w / (Bbatch * sqrt (INR N))) =
                    eta_w / (sb * sqrt (INR N))).
    { assert (Hrew : Bbatch = sb * sb) by (symmetry; exact Hsb_sq).
      rewrite Hrew.
      field; repeat split; try lra; try nra;
        try (apply Rgt_not_eq; lra);
        try (apply Rgt_not_eq; nra);
        try (apply Rgt_not_eq, sqrt_lt_R0; lra). }
    rewrite <- Hcoef.
    reflexivity.
Qed.
