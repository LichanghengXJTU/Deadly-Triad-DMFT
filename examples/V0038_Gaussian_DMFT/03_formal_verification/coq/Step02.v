From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_m_pi (M : nat) (th : Vec) (psi : nat -> Vec) (s : nat) : R :=
  dot M th (psi s) / sqrt (INR M).

Definition Step02_f_eta (M : nat) (eta : Vec) (psi : nat -> Vec) (s : nat) : R :=
  1 + dot M eta (psi s) / sqrt (INR M).

Definition Step02_R_act (M : nat) (a_act : R) (P : Param4) (psi : nat -> Vec) (s : nat) : R :=
  a_act - Step02_m_pi M (p4_pi P) psi s.

Definition Step02_delta_TD (N : nat) (gamma : R) (phi : nat -> Vec) (w : Vec) (r_rew : R) (s s_next : nat) : R :=
  r_rew + gamma * proj_V N phi w s_next - proj_V N phi w s.

Definition Step02_Fw (kc rho Delta : R) : R :=
  kc * rho * Delta.

Definition Step02_Fpi (sig_pi ka rho Delta R_act : R) : R :=
  ka * force_pi sig_pi rho Delta R_act.

Definition Step02_Feta (iprime gamma rho f_s f_sp : R) : R :=
  iprime + gamma * rho * f_s - f_sp.

Theorem v0038_step02_dirac_embedding_and_td_decomp :
  forall
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
    (N M Bbatch : nat)
    (gamma r_rew a_act sig_pi ka rho iprime etaw etapi etaf phi_s psi_s psi_sp : R)
    (phi : nat -> Vec) (w w_R : Vec) (P : Param4) (psi : nat -> Vec)
    (s s_next : nat)
    (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR Bbatch),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
  /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
  /\ ((etaw / INR Bbatch / sqrt (INR N)) *
         Step02_Fw (Step02_f_eta M (p4_aux P) psi s) rho
           (Step02_delta_TD N gamma phi (p4_w P) r_rew s s_next) * phi_s
       + (etapi / INR Bbatch / sqrt (INR M)) *
         Step02_Fpi sig_pi ka rho
           (Step02_delta_TD N gamma phi (p4_w P) r_rew s s_next)
           (Step02_R_act M a_act P psi s) * psi_s
       + (etaf / INR Bbatch / sqrt (INR M)) *
         Step02_Feta iprime gamma rho
           (Step02_f_eta M (p4_aux P) psi s)
           (Step02_f_eta M (p4_aux P) psi s_next) * psi_sp
     =
     etaw * Step02_f_eta M (p4_aux P) psi s * rho *
         Step02_delta_TD N gamma phi (p4_w P) r_rew s s_next * phi_s /
         INR Bbatch / sqrt (INR N)
     + etapi * ka *
         force_pi sig_pi rho
           (Step02_delta_TD N gamma phi (p4_w P) r_rew s s_next)
           (Step02_R_act M a_act P psi s) * psi_s /
         INR Bbatch / sqrt (INR M)
     + etaf *
         Step02_Feta iprime gamma rho
           (Step02_f_eta M (p4_aux P) psi s)
           (Step02_f_eta M (p4_aux P) psi s_next) * psi_sp /
         INR Bbatch / sqrt (INR M)).
Proof.
  intros Y1 Y2 t1 t2 G N M Bbatch gamma r_rew a_act sig_pi ka rho iprime etaw etapi etaf phi_s psi_s psi_sp phi w w_R P psi s s_next HN HM HB.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold Step02_Fw, Step02_Fpi.
    assert (HBnz : INR Bbatch <> 0) by (apply Rgt_not_eq; lra).
    assert (HNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    field; try assumption; try lra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
