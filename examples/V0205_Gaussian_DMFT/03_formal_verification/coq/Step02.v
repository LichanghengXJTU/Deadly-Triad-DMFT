From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (B N : nat) (eta_w : R) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition step02_cpi (B M : nat) (eta_pi : R) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition step02_fw_vec (cw kc rho Delta : R) (phi : Vec) : Vec :=
  fun j => cw * kc * rho * Delta * phi j.

Definition step02_fpi_vec
    (cpi fstar sig_pi rho Delta R_act : R) (psi : Vec) : Vec :=
  fun j => cpi * fstar * force_pi sig_pi rho Delta R_act * psi j.

Theorem v0205_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next)))
  /\
  (forall (B N : nat) (eta_w kc rho Delta : R) (phi : Vec),
      0 < INR B -> 0 < INR N ->
      forall j : nat,
        step02_fw_vec (step02_cw B N eta_w) kc rho Delta phi j =
        eta_w * kc * rho * Delta * phi j / (INR B * sqrt (INR N)))
  /\
  (forall (B M : nat) (eta_pi fstar sig_pi rho Delta R_act : R) (psi : Vec),
      0 < INR B -> 0 < INR M -> 0 < sig_pi ->
      forall j : nat,
        step02_fpi_vec (step02_cpi B M eta_pi) fstar sig_pi rho Delta R_act psi j =
        eta_pi * fstar * rho * Delta * R_act * psi j /
          (INR B * sqrt (INR M) * (sig_pi ^ 2))).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros B N eta_w kc rho Delta phi HB HN j.
    unfold step02_fw_vec, step02_cw.
    assert (HB0 : INR B <> 0) by (apply Rgt_not_eq; lra).
    assert (Hsqrt_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (Hsqrt_nonzero : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact Hsqrt_pos).
    assert (HBN : INR B * sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | exact Hsqrt_pos]).
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra); try assumption.
  - intros B M eta_pi fstar sig_pi rho Delta R_act psi HB HM Hsig j.
    unfold step02_fpi_vec, step02_cpi, force_pi.
    assert (HB0 : INR B <> 0) by (apply Rgt_not_eq; lra).
    assert (Hsqrt_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    assert (Hsqrt_nonzero : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact Hsqrt_pos).
    assert (Hsig_nonzero : sig_pi <> 0) by (apply Rgt_not_eq; lra).
    assert (Hsig2_pos : 0 < sig_pi ^ 2) by (apply Rmult_lt_0_compat; lra).
    assert (Hsig2_nonzero : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsig2_pos).
    assert (HBM : INR B * sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | exact Hsqrt_pos]).
    assert (Hprod : INR B * sqrt (INR M) * (sig_pi ^ 2) <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [lra | exact Hsqrt_pos] | exact Hsig2_pos]).
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra); try assumption.
Qed.
