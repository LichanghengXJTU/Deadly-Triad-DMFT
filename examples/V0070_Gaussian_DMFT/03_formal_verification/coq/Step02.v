From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0070_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (gamma rho Delta R_act sig_pi eta_w eta_pi eta_f i_n : R)
         (P : Param4)
         (phi psi : nat -> Vec)
         (state : nat) (next_state : nat -> nat)
         (G : nat -> nat -> R)
         (w_R : Vec)
         (s_eq s_eq_next : nat),
    0 < INR N ->
    0 < INR M ->
    INR Bbatch <> 0 ->
    sig_pi <> 0 ->
    (dirac_eval state
       (fun y1 => dirac_eval (next_state y1) (fun y2 => G y1 y2))
       = G state (next_state state)) /\
    (proj_V N phi w_R s_eq +
       gamma * proj_V N phi (p4_w P) s_eq_next -
       proj_V N phi (p4_w P) s_eq
       = / sqrt (INR N) *
           (dot N (fun j => w_R j - p4_w P j) (phi s_eq) +
            gamma * dot N (p4_w P) (phi s_eq_next))) /\
    ((INR Bbatch * (eta_w / (INR Bbatch * sqrt (INR N)))) *
       (rho * Delta * proj_V N phi (p4_w P) s_eq)
       = (eta_w / sqrt (INR N)) *
         (rho * Delta * proj_V N phi (p4_w P) s_eq)) /\
    ((INR Bbatch * (eta_pi / (INR Bbatch * sqrt (INR M)))) *
       ((1 + dot M (p4_aux P) (psi s_eq) / sqrt (INR M)) *
        force_pi sig_pi rho Delta R_act *
        proj_V M psi (p4_pi P) s_eq)
       = (eta_pi / sqrt (INR M)) *
         ((1 + dot M (p4_aux P) (psi s_eq) / sqrt (INR M)) *
          force_pi sig_pi rho Delta R_act *
          proj_V M psi (p4_pi P) s_eq)) /\
    ((INR Bbatch * (eta_f / (INR Bbatch * sqrt (INR M)))) *
       ((i_n + gamma * rho *
           (1 + dot M (p4_aux P) (psi s_eq) / sqrt (INR M)) -
           (1 + dot M (p4_aux P) (psi s_eq_next) / sqrt (INR M))) *
        proj_V M psi (p4_aux P) s_eq_next)
       = (eta_f / sqrt (INR M)) *
         ((i_n + gamma * rho *
             (1 + dot M (p4_aux P) (psi s_eq) / sqrt (INR M)) -
             (1 + dot M (p4_aux P) (psi s_eq_next) / sqrt (INR M))) *
          proj_V M psi (p4_aux P) s_eq_next)) /\
    (1 + dot M (p4_aux P) (psi s_eq) / sqrt (INR M)
       = (sqrt (INR M) + dot M (p4_aux P) (psi s_eq)) /
         sqrt (INR M)).
Proof.
  intros N M Bbatch gamma rho Delta R_act sig_pi eta_w eta_pi eta_f i_n
         P phi psi state next_state G w_R s_eq s_eq_next HN HM HB Hsig.
  assert (HsNpos : 0 < sqrt (INR N)).
  { apply sqrt_lt_R0. exact HN. }
  assert (HsN : sqrt (INR N) <> 0).
  { apply Rgt_not_eq. exact HsNpos. }
  assert (HsMpos : 0 < sqrt (INR M)).
  { apply sqrt_lt_R0. exact HM. }
  assert (HsM : sqrt (INR M) <> 0).
  { apply Rgt_not_eq. exact HsMpos. }
  assert (HBN : INR Bbatch * sqrt (INR N) <> 0).
  { intro Hh.
    apply Rmult_integral in Hh.
    destruct Hh as [Hh | Hh].
    - apply HB. exact Hh.
    - apply HsN. exact Hh. }
  assert (HBM : INR Bbatch * sqrt (INR M) <> 0).
  { intro Hh.
    apply Rmult_integral in Hh.
    destruct Hh as [Hh | Hh].
    - apply HB. exact Hh.
    - apply HsM. exact Hh. }
  assert (Hsig2 : sig_pi ^ 2 <> 0).
  { intro Hh.
    assert (Hh' : sig_pi * sig_pi = 0).
    { replace (sig_pi * sig_pi) with (sig_pi ^ 2) by ring. exact Hh. }
    apply Rmult_integral in Hh'.
    destruct Hh' as [Hh' | Hh'].
    - apply Hsig. exact Hh'.
    - apply Hsig. exact Hh'. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat state next_state G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w P) w_R
             s_eq s_eq_next HN).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
