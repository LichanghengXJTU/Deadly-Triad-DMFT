From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0163_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma eta_w eta_pi eta_f eta_mu B_r sig_pi rho Delta R_act
          f_eta f_eta' i_src k_c : R)
         (params : Param4)
         (phi psi : nat -> Vec)
         (w w_R : Vec)
         (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    B_r <> 0 ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (eta_w / (B_r * sqrt (INR N)) * (k_c * rho * Delta) *
       dot N (p4_w params) (phi s)
     + eta_pi / (B_r * sqrt (INR M)) *
         (f_eta * force_pi sig_pi rho Delta R_act) *
         dot N (p4_pi params) (psi s)
     + eta_f / (B_r * sqrt (INR M)) *
         (i_src + gamma * rho * f_eta - f_eta') *
         dot N (p4_aux params) (psi s_next)
     + eta_mu * (dot N (p4_pi params) (phi s) -
                 dot N (p4_mu params) (phi s))
     =
     eta_w * (k_c * rho * Delta) * dot N (p4_w params) (phi s) /
       (B_r * sqrt (INR N))
     + eta_pi * (f_eta * force_pi sig_pi rho Delta R_act) *
         dot N (p4_pi params) (psi s) /
         (B_r * sqrt (INR M))
     + eta_f * (i_src + gamma * rho * f_eta - f_eta') *
         dot N (p4_aux params) (psi s_next) /
         (B_r * sqrt (INR M))
     + eta_mu * (dot N (p4_pi params) (phi s) -
                 dot N (p4_mu params) (phi s))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi eta_f eta_mu B_r sig_pi rho
         Delta R_act f_eta f_eta' i_src k_c params phi psi w w_R s s_next
         HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp.
    exact HN.
  - assert (HsqrtN : sqrt (INR N) <> 0) by
      (apply Rgt_not_eq, sqrt_lt_R0; exact HN).
    assert (HsqrtM : sqrt (INR M) <> 0) by
      (apply Rgt_not_eq, sqrt_lt_R0; exact HM).
    assert (HdenN : B_r * sqrt (INR N) <> 0).
    { intro H0. apply Rmult_integral in H0.
      destruct H0 as [H0 | H0]; [exact (HB H0) | exact (HsqrtN H0)]. }
    assert (HdenM : B_r * sqrt (INR M) <> 0).
    { intro H0. apply Rmult_integral in H0.
      destruct H0 as [H0 | H0]; [exact (HB H0) | exact (HsqrtM H0)]. }
    assert (HdenNr : sqrt (INR N) * B_r <> 0) by
      (rewrite Rmult_comm; exact HdenN).
    assert (HdenMr : sqrt (INR M) * B_r <> 0) by
      (rewrite Rmult_comm; exact HdenM).
    assert (Hsig_mul : sig_pi * sig_pi <> 0).
    { intro H0. apply Rmult_integral in H0.
      destruct H0 as [H0 | H0]; exact (Hsig H0). }
    assert (Hsig_sq : sig_pi ^ 2 <> 0).
    { intro H0.
      assert (Hmul : sig_pi * sig_pi = 0) by
        (replace (sig_pi * sig_pi) with (sig_pi ^ 2) by ring; exact H0).
      apply Rmult_integral in Hmul.
      destruct Hmul as [H1 | H1]; exact (Hsig H1). }
    field; repeat match goal with |- _ /\ _ => split end;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
