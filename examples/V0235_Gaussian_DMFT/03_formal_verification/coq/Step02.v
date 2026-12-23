From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0235_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma sig_pi : R)
         (eta_w eta_pi eta_f : R)
         (rho feta_s feta_p i_next Delta : R)
         (p : Param4) (phi : nat -> Vec)
         (w_R w : Vec) (s s_next : nat)
         (psi_s psi_next : Vec),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\ (((sqrt (INR B) * (eta_w / (INR B * sqrt (INR N))) / sqrt (INR B)) *
            rho * feta_s * Delta * dot N (p4_w p) (phi s)
         + (sqrt (INR B) * (eta_pi / (INR B * sqrt (INR M))) / sqrt (INR B)) *
            force_pi sig_pi rho Delta
              (dot M (fun j => p4_pi p j - p4_mu p j) psi_s) *
            dot M (p4_pi p) psi_s
         + (sqrt (INR B) * (eta_f / (INR B * sqrt (INR M))) / sqrt (INR B)) *
            (i_next + gamma * rho * feta_s - feta_p) *
            dot M (p4_aux p) psi_next)
        =
        ((eta_w / (INR B * sqrt (INR N))) *
            rho * feta_s * Delta * dot N (p4_w p) (phi s)
         + (eta_pi / (INR B * sqrt (INR M))) *
            force_pi sig_pi rho Delta
              (dot M (fun j => p4_pi p j - p4_mu p j) psi_s) *
            dot M (p4_pi p) psi_s
         + (eta_f / (INR B * sqrt (INR M))) *
            (i_next + gamma * rho * feta_s - feta_p) *
            dot M (p4_aux p) psi_next)).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma sig_pi eta_w eta_pi eta_f rho feta_s feta_p i_next Delta p phi w_R w s s_next psi_s psi_next HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HB0 : INR B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsB0 : sqrt (INR B) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HB).
    assert (HsN0 : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
    assert (HsM0 : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
    assert (HBN0 : INR B * sqrt (INR N) <> 0) by
      (intro Hprod; destruct (Rmult_integral _ _ Hprod) as [Hx | Hy];
       [apply HB0; exact Hx | apply HsN0; exact Hy]).
    assert (HBM0 : INR B * sqrt (INR M) <> 0) by
      (intro Hprod; destruct (Rmult_integral _ _ Hprod) as [Hx | Hy];
       [apply HB0; exact Hx | apply HsM0; exact Hy]).
    assert (Hsig0 : sig_pi <> 0) by lra.
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
