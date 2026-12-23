From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (etaw Bbatch Ndim : R) : R :=
  etaw / (Bbatch * sqrt Ndim).

Definition Step02_cp (etap Bbatch Mdim : R) : R :=
  etap / (Bbatch * sqrt Mdim).

Definition Step02_kw (etaw Bbatch Ndim : R) : R :=
  etaw / (sqrt Bbatch * sqrt Ndim).

Definition Step02_kp (etap Bbatch Mdim : R) : R :=
  etap / (sqrt Bbatch * sqrt Mdim).

Definition Step02_Fw (rho Delta : R) : R :=
  rho * Delta.

Definition Step02_Fpi (fstar sigpi rho Delta Ract : R) : R :=
  fstar * force_pi sigpi rho Delta Ract.

Definition Step02_Gw_direct (cw Fw phis : R) : R :=
  cw * Fw * phis.

Definition Step02_Gw_scaled (kw Fw phis Bbatch : R) : R :=
  kw * (Fw * phis / sqrt Bbatch).

Definition Step02_Gpi_direct (cp Fpi psis : R) : R :=
  cp * Fpi * psis.

Definition Step02_Gpi_scaled (kp Fpi psis Bbatch : R) : R :=
  kp * (Fpi * psis / sqrt Bbatch).

Theorem v0176_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
    (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
    (Bbatch Ndim Mdim etaw etap sigpi rho Delta Ract fstar phis psis : R),
    0 < INR N ->
    0 < Bbatch ->
    0 < Ndim ->
    0 < Mdim ->
    0 < sigpi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    Step02_Fpi fstar sigpi rho Delta Ract * sigpi ^ 2 =
      fstar * rho * Delta * Ract /\
    Step02_kw etaw Bbatch Ndim = sqrt Bbatch * Step02_cw etaw Bbatch Ndim /\
    Step02_kp etap Bbatch Mdim = sqrt Bbatch * Step02_cp etap Bbatch Mdim /\
    Step02_Gw_direct (Step02_cw etaw Bbatch Ndim) (Step02_Fw rho Delta) phis =
      Step02_Gw_scaled (Step02_kw etaw Bbatch Ndim) (Step02_Fw rho Delta) phis Bbatch /\
    Step02_Gpi_direct (Step02_cp etap Bbatch Mdim)
      (Step02_Fpi fstar sigpi rho Delta Ract) psis =
      Step02_Gpi_scaled (Step02_kp etap Bbatch Mdim)
        (Step02_Fpi fstar sigpi rho Delta Ract) psis Bbatch.
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next
         Bbatch Ndim Mdim etaw etap sigpi rho Delta Ract fstar phis psis
         HN HB HNdim HMdim Hsig.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - unfold Step02_Fpi, force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra).
  - unfold Step02_kw, Step02_cw.
    set (sb := sqrt Bbatch).
    set (sn := sqrt Ndim).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsn_pos : 0 < sn) by (unfold sn; apply sqrt_lt_R0; lra).
    assert (Hsb2 : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    rewrite <- Hsb2.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; assumption);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
             [apply Rmult_lt_0_compat; assumption | assumption]);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
             [assumption | apply Rmult_lt_0_compat; assumption]).
  - unfold Step02_kp, Step02_cp.
    set (sb := sqrt Bbatch).
    set (sm := sqrt Mdim).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsm_pos : 0 < sm) by (unfold sm; apply sqrt_lt_R0; lra).
    assert (Hsb2 : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    rewrite <- Hsb2.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; assumption);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
             [apply Rmult_lt_0_compat; assumption | assumption]);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
             [assumption | apply Rmult_lt_0_compat; assumption]).
  - unfold Step02_Gw_direct, Step02_Gw_scaled,
           Step02_cw, Step02_kw, Step02_Fw.
    set (sb := sqrt Bbatch).
    set (sn := sqrt Ndim).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsn_pos : 0 < sn) by (unfold sn; apply sqrt_lt_R0; lra).
    assert (Hsb2 : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    rewrite <- Hsb2.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; assumption);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
             [apply Rmult_lt_0_compat; assumption | assumption]);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
             [assumption | apply Rmult_lt_0_compat; assumption]).
  - unfold Step02_Gpi_direct, Step02_Gpi_scaled,
           Step02_cp, Step02_kp, Step02_Fpi, force_pi.
    set (sb := sqrt Bbatch).
    set (sm := sqrt Mdim).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsm_pos : 0 < sm) by (unfold sm; apply sqrt_lt_R0; lra).
    assert (Hsb2 : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    rewrite <- Hsb2.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat; assumption);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
             [apply Rmult_lt_0_compat; assumption | assumption]);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
             [assumption | apply Rmult_lt_0_compat; assumption]).
Qed.
