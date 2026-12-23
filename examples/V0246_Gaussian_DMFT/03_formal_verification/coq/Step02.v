From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_Fw (kc rho Delta : R) (phi_s : Vec) : Vec :=
  fun j => kc * rho * Delta * phi_s j.

Definition step02_Fpi (ka sig_pi rho Delta R_act : R) (psi_s : Vec) : Vec :=
  fun j => ka * force_pi sig_pi rho Delta R_act * psi_s j.

Theorem v0246_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi psi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat) (p : Param3)
         (B_r eta_w eta_pi kc ka rho Delta R_act sig_pi c_w c_pi kappa_w : R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    sig_pi <> 0 ->
    c_w = eta_w / (B_r * sqrt (INR N)) ->
    c_pi = eta_pi / (B_r * sqrt (INR M)) ->
    kappa_w = sqrt B_r * c_w ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (kappa_w = eta_w / (sqrt B_r * sqrt (INR N)) /\
     dot N (p_w p)
       (fun j => c_w * step02_Fw kc rho Delta (phi s) j) =
       (eta_w / (B_r * sqrt (INR N))) * kc * rho * Delta *
         dot N (p_w p) (phi s) /\
     dot M (p_pi p)
       (fun j => c_pi * step02_Fpi ka sig_pi rho Delta R_act (psi s) j) =
       (eta_pi / (B_r * sqrt (INR M))) * ka *
         force_pi sig_pi rho Delta R_act *
         dot M (p_pi p) (psi s) /\
     dot M (p_mu p) (fun _ => 0) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi psi w w_R s s_next p
         B_r eta_w eta_pi kc ka rho Delta R_act sig_pi c_w c_pi kappa_w
         HN HM HB Hsig Hcw Hcp Hkw.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite Hkw, Hcw.
    set (sb := sqrt B_r).
    set (sN := sqrt (INR N)).
    assert (Hsb_sq : sb * sb = B_r) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (HsN_pos : 0 < sN) by (unfold sN; apply sqrt_lt_R0; lra).
    assert (Hsb_nz : sb <> 0) by (apply Rgt_not_eq; exact Hsb_pos).
    assert (HsN_nz : sN <> 0) by (apply Rgt_not_eq; exact HsN_pos).
    assert (Hsb_sq_pos : 0 < sb * sb) by (apply Rmult_lt_0_compat; [exact Hsb_pos | exact Hsb_pos]).
    assert (Hsb_sq_nz : sb * sb <> 0) by (apply Rgt_not_eq; exact Hsb_sq_pos).
    assert (Hden1_pos : 0 < (sb * sb) * sN) by (apply Rmult_lt_0_compat; [exact Hsb_sq_pos | exact HsN_pos]).
    assert (Hden1 : (sb * sb) * sN <> 0) by (apply Rgt_not_eq; exact Hden1_pos).
    assert (Hden2_pos : 0 < sb * sN) by (apply Rmult_lt_0_compat; [exact Hsb_pos | exact HsN_pos]).
    assert (Hden2 : sb * sN <> 0) by (apply Rgt_not_eq; exact Hden2_pos).
    rewrite <- Hsb_sq.
    field; repeat split; try assumption; try lra.
  - unfold dot, step02_Fw.
    transitivity
      (sumN N (fun j =>
        (c_w * kc * rho * Delta) * (p_w p j * phi s j))).
    + apply sumN_ext. intros j Hj. ring.
    + rewrite sumN_scale_l. rewrite Hcw. reflexivity.
  - unfold dot, step02_Fpi.
    transitivity
      (sumN M (fun j =>
        (c_pi * ka * force_pi sig_pi rho Delta R_act) * (p_pi p j * psi s j))).
    + apply sumN_ext. intros j Hj. ring.
    + rewrite sumN_scale_l. rewrite Hcp. reflexivity.
  - unfold dot.
    transitivity (sumN M (fun _ : nat => 0)).
    + apply sumN_ext. intros j Hj. ring.
    + apply sumN_zero.
Qed.
