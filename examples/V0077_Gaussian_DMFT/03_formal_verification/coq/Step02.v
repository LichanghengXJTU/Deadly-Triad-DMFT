From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w B_r : R) (N : nat) : R :=
  eta_w / (B_r * sqrt (INR N)).

Definition step02_kw (eta_w B_r : R) (N : nat) : R :=
  sqrt B_r * step02_cw eta_w B_r N.

Definition step02_cpi (eta_pi B_r : R) (M : nat) : R :=
  eta_pi / (B_r * sqrt (INR M)).

Definition step02_cmu (eta_mu B_r : R) (N : nat) : R :=
  eta_mu / (B_r * sqrt (INR N)).

Definition step02_Fmu (eta_mu v : R) : R :=
  eta_mu * v.

Definition step02_Fw (kc rho Delta phi_s : R) : R :=
  kc * rho * Delta * phi_s.

Definition step02_Fpi (ka rho Delta R_act psi_s sig_pi : R) : R :=
  ka * force_pi sig_pi rho Delta R_act * psi_s.

Lemma step02_mul_nonzero : forall a b : R, a <> 0 -> b <> 0 -> a * b <> 0.
Proof.
  intros a b Ha Hb H.
  apply Rmult_integral in H.
  destruct H as [H|H].
  - exact (Ha H).
  - exact (Hb H).
Qed.

Lemma step02_sqrt_sqr : forall x : R, 0 <= x -> sqrt x * sqrt x = x.
Proof.
  intros x Hx.
  assert (H : Rsqr (sqrt x) = x) by (apply Rsqr_sqrt; exact Hx).
  unfold Rsqr in H.
  exact H.
Qed.

Theorem v0077_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  (forall (eta_w eta_pi eta_mu B_r sig_pi : R) (N M : nat) (P : Param3) (s : nat)
          (kc ka rho Delta R_act : R),
      0 < B_r -> 0 < sig_pi -> 0 < INR N -> 0 < INR M -> eta_mu = 0 ->
      step02_kw eta_w B_r N = eta_w / (sqrt B_r * sqrt (INR N)) /\
      step02_cmu eta_mu B_r N = 0 /\
      step02_Fmu eta_mu ((p_mu P) s) = 0 /\
      (step02_kw eta_w B_r N / sqrt B_r) *
        step02_Fw kc rho Delta ((p_w P) s) =
        eta_w / (B_r * sqrt (INR N)) *
          (kc * rho * Delta * ((p_w P) s)) /\
      step02_cpi eta_pi B_r M *
        step02_Fpi ka rho Delta R_act ((p_pi P) s) sig_pi =
        eta_pi / (B_r * sqrt (INR M) * sig_pi ^ 2) *
          (ka * rho * Delta * R_act * ((p_pi P) s))).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros eta_w eta_pi eta_mu B_r sig_pi N M P s kc ka rho Delta R_act HB Hsig HN HM Hmu.
    repeat match goal with |- _ /\ _ => split end.
    + unfold step02_kw, step02_cw.
      set (sb := sqrt B_r).
      assert (HleB : 0 <= B_r) by lra.
      assert (Hsb_sq : sb * sb = B_r) by (unfold sb; apply step02_sqrt_sqr; exact HleB).
      assert (Hsb_nz : sb <> 0) by (unfold sb; apply Rgt_not_eq, sqrt_lt_R0; exact HB).
      assert (HsN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
      assert (Hsb2_nz : sb * sb <> 0) by (apply step02_mul_nonzero; assumption).
      assert (Hden1 : (sb * sb) * sqrt (INR N) <> 0) by (apply step02_mul_nonzero; assumption).
      assert (Hden2 : sb * sqrt (INR N) <> 0) by (apply step02_mul_nonzero; assumption).
      rewrite <- Hsb_sq.
      field; repeat split;
        try assumption;
        try (apply step02_mul_nonzero; assumption);
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
        try lra;
        try nra.
    + unfold step02_cmu.
      rewrite Hmu.
      unfold Rdiv.
      rewrite Rmult_0_l.
      reflexivity.
    + unfold step02_Fmu.
      rewrite Hmu.
      rewrite Rmult_0_l.
      reflexivity.
    + unfold step02_kw, step02_cw, step02_Fw.
      set (sb := sqrt B_r).
      assert (HleB : 0 <= B_r) by lra.
      assert (Hsb_sq : sb * sb = B_r) by (unfold sb; apply step02_sqrt_sqr; exact HleB).
      assert (Hsb_nz : sb <> 0) by (unfold sb; apply Rgt_not_eq, sqrt_lt_R0; exact HB).
      assert (HsN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
      assert (Hsb2_nz : sb * sb <> 0) by (apply step02_mul_nonzero; assumption).
      assert (Hden1 : (sb * sb) * sqrt (INR N) <> 0) by (apply step02_mul_nonzero; assumption).
      rewrite <- Hsb_sq.
      field; repeat split;
        try assumption;
        try (apply step02_mul_nonzero; assumption);
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
        try lra;
        try nra.
    + unfold step02_cpi, step02_Fpi, force_pi.
      assert (HBnz : B_r <> 0) by lra.
      assert (HsM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
      assert (Hsig2_nz : sig_pi ^ 2 <> 0) by nra.
      assert (HBM_nz : B_r * sqrt (INR M) <> 0) by (apply step02_mul_nonzero; assumption).
      assert (HBM2_nz : B_r * sqrt (INR M) * sig_pi ^ 2 <> 0) by (apply step02_mul_nonzero; assumption).
      field; repeat split;
        try assumption;
        try (apply step02_mul_nonzero; assumption);
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
        try lra;
        try nra.
Qed.
