From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0194_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (B_r gamma etaw etapi etaf sig_pi : R)
         (phi psi : nat -> Vec) (X : Param4) (w_R : Vec)
         (s s_next : nat) (i_prime rho Delta R_act : R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    (dirac_eval X (fun x : Param4 =>
       dirac_eval s_next (fun y : nat =>
         dot N (p4_w x) (phi y) + dot M (p4_pi x) (psi y) +
         dot M (p4_mu x) (psi s) + dot M (p4_aux x) (psi y)))
     = dot N (p4_w X) (phi s_next) + dot M (p4_pi X) (psi s_next) +
       dot M (p4_mu X) (psi s) + dot M (p4_aux X) (psi s_next)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w X) s_next -
       proj_V N phi (p4_w X) s
     = / sqrt (INR N) *
       (dot N (fun j => w_R j - p4_w X j) (phi s) +
        gamma * dot N (p4_w X) (phi s_next))) /\
    (let fs := 1 + dot M (p4_aux X) (psi s) / sqrt (INR M) in
     let fsp := 1 + dot M (p4_aux X) (psi s_next) / sqrt (INR M) in
     let Ueta := i_prime + gamma * rho * fs - fsp in
     rho * Delta *
       ((etaw / (B_r * sqrt (INR N))) * fs * dot N (p4_w X) (phi s) +
        (etapi / (B_r * sqrt (INR M))) * R_act *
          dot M (p4_pi X) (psi s) / (sig_pi * sig_pi))
     + (etaf / (B_r * sqrt (INR M))) * Ueta *
         dot M (p4_aux X) (psi s_next)
     =
     etaw * fs * rho * Delta * dot N (p4_w X) (phi s) /
       (B_r * sqrt (INR N)) +
     etapi * rho * Delta * R_act * dot M (p4_pi X) (psi s) /
       (B_r * sqrt (INR M) * (sig_pi * sig_pi)) +
     etaf * Ueta * dot M (p4_aux X) (psi s_next) /
       (B_r * sqrt (INR M))).
Proof.
  intros N M B_r gamma etaw etapi etaf sig_pi phi psi X w_R s s_next
         i_prime rho Delta R_act HN HM HB Hsig.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold dirac_eval; reflexivity.
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w X) w_R s s_next HN).
  - cbv zeta.
    assert (HsN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
    assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HBnz : B_r <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HsNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsN).
    assert (HsMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsM).
    assert (Hsig_nz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
    assert (Hsig2_nz : sig_pi * sig_pi <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact Hsig | exact Hsig]).
    assert (HdN_nz : B_r * sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsN]).
    assert (HdM_nz : B_r * sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsM]).
    assert (HdMsig2_nz : B_r * sqrt (INR M) * (sig_pi * sig_pi) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact HB | exact HsM] | apply Rmult_lt_0_compat; [exact Hsig | exact Hsig]]).
    field; repeat match goal with
                  | |- _ /\ _ => split
                  end;
      try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra).
Qed.
