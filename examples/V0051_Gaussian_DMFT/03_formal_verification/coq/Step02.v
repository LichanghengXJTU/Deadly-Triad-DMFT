From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_c_w (eta_w : R) (B N : nat) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition Step02_c_pi (eta_pi : R) (B M : nat) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition Step02_c_eta (eta_f : R) (B M : nat) : R :=
  eta_f / (INR B * sqrt (INR M)).

Definition Step02_f_eta (M : nat) (eta : Vec) (psi : nat -> Vec) (s : nat) : R :=
  1 + dot M eta (psi s) / sqrt (INR M).

Definition Step02_F_w (N : nat) (x_s rho Delta : R)
    (w : Vec) (phi : nat -> Vec) (s : nat) : R :=
  (1 + x_s / 2) * rho * Delta * dot N w (phi s).

Definition Step02_F_pi (M : nat) (sig_pi rho Delta R_act f_eta : R)
    (pi_vec : Vec) (psi : nat -> Vec) (s : nat) : R :=
  f_eta * force_pi sig_pi rho Delta R_act * dot M pi_vec (psi s).

Definition Step02_F_eta (M : nat) (ireward gamma rho f_eta f_eta_next : R)
    (mu_vec : Vec) (psi : nat -> Vec) (s_next : nat) : R :=
  (ireward + gamma * rho * f_eta - f_eta_next) * dot M mu_vec (psi s_next).

Theorem v0051_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (eta_w eta_pi eta_f sig_pi x_s rho Delta R_act ireward gamma : R)
         (p : Param4)
         (phi psi : nat -> Vec)
         (w w_R : Vec)
         (s s0 s_next : nat)
         (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    ( dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1) )
    /\
    ( proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) )
    /\
    ( sqrt (INR B) * Step02_c_w eta_w B N
      + Step02_c_w eta_w B N * Step02_F_w N x_s rho Delta (p4_w p) phi s0
      + Step02_c_pi eta_pi B M *
          Step02_F_pi M sig_pi rho Delta R_act
            (Step02_f_eta M (p4_aux p) psi s0) (p4_pi p) psi s0
      + Step02_c_eta eta_f B M *
          Step02_F_eta M ireward gamma rho
            (Step02_f_eta M (p4_aux p) psi s0)
            (Step02_f_eta M (p4_aux p) psi s_next)
            (p4_mu p) psi s_next
      =
      eta_w / (sqrt (INR B) * sqrt (INR N))
      + eta_w * (1 + x_s / 2) * rho * Delta * dot N (p4_w p) (phi s0)
          / (INR B * sqrt (INR N))
      + eta_pi * Step02_f_eta M (p4_aux p) psi s0
          * force_pi sig_pi rho Delta R_act * dot M (p4_pi p) (psi s0)
          / (INR B * sqrt (INR M))
      + eta_f
          * (ireward + gamma * rho * Step02_f_eta M (p4_aux p) psi s0
             - Step02_f_eta M (p4_aux p) psi s_next)
          * dot M (p4_mu p) (psi s_next)
          / (INR B * sqrt (INR M)) ).
Proof.
  intros N M B eta_w eta_pi eta_f sig_pi x_s rho Delta R_act ireward gamma
         p phi psi w w_R s s0 s_next Y1 Y2 t1 t2 G HN HM HB Hsigp.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold Step02_c_w, Step02_c_pi, Step02_c_eta,
           Step02_F_w, Step02_F_pi, Step02_F_eta, Step02_f_eta.
    set (sb := sqrt (INR B)) in *.
    assert (Hsbpos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsb_sq : sb * sb = INR B) by (unfold sb; apply sqrt_sqrt; lra).
    assert (HSNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HSMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    rewrite <- Hsb_sq.
    field; repeat split; try (apply Rgt_not_eq; nra); try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
