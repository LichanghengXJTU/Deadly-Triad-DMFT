From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0089_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (B_r sig_pi gamma eta_w eta_pi k_c k_a rho Delta R_act phi_s psi_s : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s)
          + gamma * dot N w (phi s_next)))
    /\
    ((eta_w / (B_r * sqrt (INR N))) * B_r *
       (k_c * rho * Delta * phi_s)
       = (sqrt B_r * (eta_w / (B_r * sqrt (INR N)))) * sqrt B_r *
         (k_c * rho * Delta * phi_s))
    /\
    ((eta_pi / (B_r * sqrt (INR M))) * B_r *
       (k_a * force_pi sig_pi rho Delta R_act * psi_s)
       = eta_pi * (k_a * rho * Delta * R_act * psi_s /
                   (sqrt (INR M) * sig_pi ^ 2)))
    /\
    (sig_pi ^ 2 * (k_a * force_pi sig_pi rho Delta R_act * psi_s)
       = k_a * rho * Delta * R_act * psi_s).
Proof.
  intros Y1 Y2 t1 t2 G N M B_r sig_pi gamma eta_w eta_pi k_c k_a
         rho Delta R_act phi_s psi_s phi w w_R s s_next HN HM HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - remember (eta_w / (B_r * sqrt (INR N))) as cw eqn:Hcw.
    remember (k_c * rho * Delta * phi_s) as Fw eqn:HFw.
    assert (HsqrtB : sqrt B_r * sqrt B_r = B_r) by
      (apply sqrt_sqrt; lra).
    assert (Hmult : (sqrt B_r * cw) * sqrt B_r = cw * B_r).
    { transitivity (cw * (sqrt B_r * sqrt B_r)).
      - ring.
      - rewrite HsqrtB; ring. }
    rewrite Hmult.
    ring.
  - assert (HBnz : B_r <> 0) by (apply Rgt_not_eq; exact HB).
    assert (Hspos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    assert (HMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact Hspos).
    assert (Hsnz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
    assert (Hs2pos : 0 < sig_pi ^ 2).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      apply Rmult_lt_0_compat; lra. }
    assert (Hs2nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hs2pos).
    assert (HP1pos : 0 < B_r * sqrt (INR M))
      by (apply Rmult_lt_0_compat; assumption).
    assert (HP1nz : B_r * sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; exact HP1pos).
    assert (HP2pos : 0 < sqrt (INR M) * sig_pi ^ 2)
      by (apply Rmult_lt_0_compat; assumption).
    assert (HP2nz : sqrt (INR M) * sig_pi ^ 2 <> 0)
      by (apply Rgt_not_eq; exact HP2pos).
    unfold force_pi.
    field; repeat match goal with
                  | |- _ /\ _ => split
                  end;
      try assumption; try lra.
  - assert (Hsnz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
    assert (Hs2pos : 0 < sig_pi ^ 2).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      apply Rmult_lt_0_compat; lra. }
    assert (Hs2nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hs2pos).
    unfold force_pi.
    field; repeat match goal with
                  | |- _ /\ _ => split
                  end;
      try assumption; try lra.
Qed.
