From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0153_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma sig_pi eta_f rho Delta R_act ind : R)
         (Phi psi psi' : nat -> Vec)
         (w wR : Vec)
         (p : Param4)
         (s s_next : nat)
         (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    dirac_eval s (fun s0 : nat => dirac_eval s_next (fun s1 : nat => G s0 s1)) = G s s_next /\
    (proj_V N Phi wR s + gamma * proj_V N Phi w s_next - proj_V N Phi w s =
       / sqrt (INR N) * (dot N (fun j => wR j - w j) (Phi s) +
                          gamma * dot N w (Phi s_next))) /\
    ((sig_pi ^ 2 + 1) * rho * Delta * R_act *
       (1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) *
       dot M (p4_pi p) (psi s) / sig_pi ^ 2 =
     rho * Delta * R_act *
       (1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) *
       dot M (p4_pi p) (psi s) +
     rho * Delta * R_act *
       (1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) *
       dot M (p4_pi p) (psi s) / sig_pi ^ 2) /\
    (eta_f / (INR B * sqrt (INR M)) *
       (INR B * dot M (p4_pi p) (psi' s_next) *
          (ind + gamma * rho *
             (1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) -
           (1 + dot M (p4_aux p) (psi' s_next) / sqrt (INR M)))) =
     eta_f / sqrt (INR M) * dot M (p4_pi p) (psi' s_next) *
       ((gamma * rho - 1) + ind +
        (gamma * rho * dot M (p4_aux p) (psi s) -
         dot M (p4_aux p) (psi' s_next)) / sqrt (INR M))).
Proof.
  intros N M B gamma sig_pi eta_f rho Delta R_act ind Phi psi psi' w wR p s s_next G HN HM HB Hsp.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination (Y1:=nat) (Y2:=nat) s (fun _ : nat => s_next) G).
  - exact (eq03_v0001_td_residual_decomp N gamma Phi w wR s s_next HN).
  - assert (HM0 : INR M <> 0) by (apply Rgt_not_eq; exact HM).
    assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsMpos).
    assert (HsM2 : sqrt (INR M) ^ 2 <> 0).
    { intro Hzero. apply HsM.
      assert (Hmul : sqrt (INR M) * sqrt (INR M) = 0) by nra.
      destruct (Rmult_integral _ _ Hmul) as [H | H]; exact H. }
    assert (Hsp2 : sig_pi ^ 2 <> 0).
    { intro Hzero. apply Hsp.
      assert (Hmul : sig_pi * sig_pi = 0) by nra.
      destruct (Rmult_integral _ _ Hmul) as [H | H]; exact H. }
    field; repeat split; try exact Hsp; try exact Hsp2;
      try exact HM0; try exact HsM; try exact HsM2; try lra; try nra.
  - assert (HB0 : INR B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HM0 : INR M <> 0) by (apply Rgt_not_eq; exact HM).
    assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsMpos).
    assert (HBsm_pos : 0 < INR B * sqrt (INR M))
      by (apply Rmult_lt_0_compat; [exact HB | exact HsMpos]).
    assert (HBsm : INR B * sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; exact HBsm_pos).
    field; repeat split; try exact HB0; try exact HM0;
      try exact HsM; try exact HBsm; try lra; try nra.
Qed.
