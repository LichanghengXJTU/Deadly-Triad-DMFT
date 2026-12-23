From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (eta_w : R) (Bbatch N : nat) : R :=
  eta_w / (INR Bbatch * sqrt (INR N)).

Definition Step02_cpi (eta_pi : R) (Bbatch M : nat) : R :=
  eta_pi / (INR Bbatch * sqrt (INR M)).

Definition Step02_Fw (N : nat) (phi : nat -> Vec) (w : Vec)
  (rho Delta : R) (s : nat) : R :=
  rho * Delta * proj_V N phi w s.

Definition Step02_Fpi (sig_pi rho Delta R_act k0 : R) : R :=
  k0 * force_pi sig_pi rho Delta R_act.

Theorem v0241_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (gamma eta_w eta_pi rho Delta R_act k0 sig_pi : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 =>
       dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (Step02_cw eta_w Bbatch N * Step02_Fw N phi w rho Delta s +
       Step02_cpi eta_pi Bbatch M *
         Step02_Fpi sig_pi rho Delta R_act k0 =
     eta_w * rho * Delta * proj_V N phi w s /
       (INR Bbatch * sqrt (INR N)) +
     eta_pi * k0 * force_pi sig_pi rho Delta R_act /
       (INR Bbatch * sqrt (INR M))).
Proof.
  intros N M Bbatch gamma eta_w eta_pi rho Delta R_act k0 sig_pi
         phi w w_R s s_next t1 t2 G HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold Step02_cw, Step02_cpi, Step02_Fw, Step02_Fpi.
    assert (HBnz : INR Bbatch <> 0) by lra.
    assert (HNs : sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HMs : sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HBN : INR Bbatch * sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [lra | apply sqrt_lt_R0; lra]).
    assert (HBM : INR Bbatch * sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [lra | apply sqrt_lt_R0; lra]).
    assert (HBN' : sqrt (INR N) * INR Bbatch <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [apply sqrt_lt_R0; lra | lra]).
    assert (HBM' : sqrt (INR M) * INR Bbatch <> 0) by
      (apply Rgt_not_eq; apply Rmult_lt_0_compat;
       [apply sqrt_lt_R0; lra | lra]).
    assert (Hsig_nz : sig_pi <> 0) by lra.
    assert (Hsig2 : sig_pi ^ 2 <> 0) by
      (apply Rgt_not_eq; nra).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           [lra | apply sqrt_lt_R0; lra]);
      try (apply Rgt_not_eq; apply Rmult_lt_0_compat;
           [apply sqrt_lt_R0; lra | lra]);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
