From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_f_eta (M : nat) (Phi : Param4) (psi_s : Vec) : R :=
  1 + dot M (p4_aux Phi) psi_s / sqrt (INR M).

Definition Step02_m_pi (M : nat) (Phi : Param4) (psi_s : Vec) : R :=
  dot M (p4_pi Phi) psi_s / sqrt (INR M).

Definition Step02_m_mu (M : nat) (Phi : Param4) (psi_s : Vec) : R :=
  dot M (p4_mu Phi) psi_s / sqrt (INR M).

Definition Step02_tau (M : nat) (Phi : Param4) (psi_s : Vec) : R :=
  Step02_m_mu M Phi psi_s - Step02_m_pi M Phi psi_s.

Definition Step02_Fw (cw kc rho Delta phi_s : R) : R :=
  cw * kc * rho * Delta * phi_s.

Definition Step02_Fpi (cpi sig_pi rho Delta R_act f_eta psi_s : R) : R :=
  cpi * f_eta * force_pi sig_pi rho Delta R_act * psi_s.

Definition Step02_Feta
    (ceta i_next gamma rho f_eta f_eta_next psi_next : R) : R :=
  ceta * (i_next + gamma * rho * f_eta - f_eta_next) * psi_next.

Definition Step02_Ftotal
    (cw cpi ceta kc sig_pi rho Delta R_act i_next gamma
     f_eta f_eta_next phi_s psi_s psi_next : R) : R :=
  Step02_Fw cw kc rho Delta phi_s +
  Step02_Fpi cpi sig_pi rho Delta R_act f_eta psi_s +
  0 +
  Step02_Feta ceta i_next gamma rho f_eta f_eta_next psi_next.

Theorem v0046_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (Gfun : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma cw cpi ceta kc sig_pi rho Delta a_act i_next : R)
         (phi : nat -> Vec)
         (w w_R phi_s_vec psi_s_vec psi_next_vec : Vec)
         (Phi : Param4) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1)
                                      (fun y2 => Gfun y1 y2)) =
       Gfun t1 (t2 t1)) /\
    (proj_V N phi w_R s +
       gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (Step02_tau M Phi psi_s_vec =
       dot M (p4_mu Phi) psi_s_vec / sqrt (INR M) -
       dot M (p4_pi Phi) psi_s_vec / sqrt (INR M)) /\
    (Step02_Ftotal cw cpi ceta kc sig_pi rho Delta
         (a_act - dot M (p4_pi Phi) psi_s_vec / sqrt (INR M))
         i_next gamma
         (Step02_f_eta M Phi psi_s_vec)
         (Step02_f_eta M Phi psi_next_vec)
         (dot N (p4_w Phi) phi_s_vec / sqrt (INR N))
         (dot M (p4_aux Phi) psi_s_vec / sqrt (INR M))
         (dot M (p4_aux Phi) psi_next_vec / sqrt (INR M)) =
       cw * kc * rho * Delta *
         (dot N (p4_w Phi) phi_s_vec / sqrt (INR N)) +
       cpi * (1 + dot M (p4_aux Phi) psi_s_vec / sqrt (INR M)) *
         rho * Delta *
         ((a_act - dot M (p4_pi Phi) psi_s_vec / sqrt (INR M)) /
            sig_pi ^ 2) *
         (dot M (p4_aux Phi) psi_s_vec / sqrt (INR M)) +
       ceta *
         (i_next +
          gamma * rho *
            (1 + dot M (p4_aux Phi) psi_s_vec / sqrt (INR M)) -
          (1 + dot M (p4_aux Phi) psi_next_vec / sqrt (INR M))) *
         (dot M (p4_aux Phi) psi_next_vec / sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 Gfun N M gamma cw cpi ceta kc sig_pi rho Delta
         a_act i_next phi w w_R phi_s_vec psi_s_vec psi_next_vec Phi s s_next
         HN HM Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 Gfun).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold Step02_tau, Step02_m_mu, Step02_m_pi.
    reflexivity.
  - unfold Step02_Ftotal, Step02_Fw, Step02_Fpi, Step02_Feta,
           Step02_f_eta, force_pi.
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro Hsq.
      apply Hsig.
      replace (sig_pi ^ 2) with (sig_pi * sig_pi) in Hsq by ring.
      apply Rmult_integral in Hsq.
      destruct Hsq; assumption. }
    field; repeat split; try lra; try nra; try assumption;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
