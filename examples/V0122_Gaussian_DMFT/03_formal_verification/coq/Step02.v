From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_f_eta (M : nat) (eta psi : Vec) : R :=
  1 + dot M eta psi / sqrt (INR M).

Definition step02_c_w (N Bn : nat) (eta_w : R) : R :=
  eta_w / (INR Bn * sqrt (INR N)).

Definition step02_c_pi (M Bn : nat) (eta_pi : R) : R :=
  eta_pi / (INR Bn * sqrt (INR M)).

Definition step02_c_eta (M Bn : nat) (eta_f : R) : R :=
  eta_f / (INR Bn * sqrt (INR M)).

Definition step02_Fw (rho fstar Delta : R) (phi : Vec) : Vec :=
  fun j : nat => rho * fstar * Delta * phi j.

Definition step02_Fpi (M : nat) (sig_pi rho f_eta Delta R_act : R)
    (psi : Vec) : Vec :=
  fun j : nat => force_pi sig_pi (rho * f_eta) Delta R_act * psi j.

Definition step02_Feta (i_base gamma rho f_eta f_eta' : R)
    (psi' : Vec) : Vec :=
  fun j : nat => (i_base + gamma * rho * f_eta - f_eta') * psi' j.

Theorem v0122_step02_dirac_embedding_and_td_decomp :
  forall (N M Bn : nat)
         (gamma eta_w eta_pi eta_f rho fstar Delta R_act sig_pi i_base b_mu : R)
         (X : Param4) (w_R : Vec)
         (phi psi : nat -> Vec)
         (s s_next : nat)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bn ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w X) s_next -
        proj_V N phi (p4_w X) s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - (p4_w X) j) (phi s) +
         gamma * dot N (p4_w X) (phi s_next))) /\
    ((b_mu + dot M (p4_mu X) (psi s) / sqrt (INR M)) -
        (dot M (p4_pi X) (psi s) / sqrt (INR M)) =
      b_mu + (dot M (p4_mu X) (psi s) - dot M (p4_pi X) (psi s)) / sqrt (INR M)) /\
    (forall j : nat,
      INR Bn * step02_c_w N Bn eta_w * step02_Fw rho fstar Delta (phi s) j =
      (eta_w / sqrt (INR N)) * (rho * fstar * Delta * phi s j)) /\
    (forall j : nat,
      INR Bn * step02_c_pi M Bn eta_pi *
        step02_Fpi M sig_pi rho (step02_f_eta M (p4_aux X) (psi s))
          Delta R_act (psi s) j =
      (eta_pi / sqrt (INR M)) *
        (rho * step02_f_eta M (p4_aux X) (psi s) * Delta * R_act /
          (sig_pi ^ 2) * psi s j)) /\
    (forall j : nat,
      INR Bn * step02_c_eta M Bn eta_f *
        step02_Feta i_base gamma rho
          (step02_f_eta M (p4_aux X) (psi s))
          (step02_f_eta M (p4_aux X) (psi s_next)) (psi s_next) j =
      (eta_f / sqrt (INR M)) *
        ((i_base + gamma * rho * step02_f_eta M (p4_aux X) (psi s) -
          step02_f_eta M (p4_aux X) (psi s_next)) * psi s_next j)).
Proof.
  intros N M Bn gamma eta_w eta_pi eta_f rho fstar Delta R_act sig_pi i_base b_mu
         X w_R phi psi s s_next t1 t2 G HN HM HB Hsig.
  assert (HN_nz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HM_nz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  assert (HB_nz : INR Bn <> 0) by (apply Rgt_not_eq; lra).
  assert (HB_N_nz : INR Bn * sqrt (INR N) <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  assert (HB_M_nz : INR Bn * sqrt (INR M) <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0; lra]).
  assert (Hsig_nz : sig_pi <> 0) by (apply Rgt_not_eq; lra).
  assert (H_sig2_nz : sig_pi ^ 2 <> 0) by (apply pow_nonzero; exact Hsig_nz).
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w X) w_R s s_next HN).
  - field; repeat match goal with |- _ /\ _ => split end; assumption.
  - intros j. unfold step02_c_w, step02_Fw.
    field; repeat match goal with |- _ /\ _ => split end; assumption.
  - intros j. unfold step02_c_pi, step02_Fpi, force_pi.
    field; repeat match goal with |- _ /\ _ => split end; assumption.
  - intros j. unfold step02_c_eta, step02_Feta.
    field; repeat match goal with |- _ /\ _ => split end; assumption.
Qed.
