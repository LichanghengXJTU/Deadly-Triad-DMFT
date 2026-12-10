From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0039_step05_grouped_order_parameters :
  forall
    (HDD HDt Htt UwD UpD UeD UwT UpT UeT Qww Qwp Qwe Qpp Qpe Qee JD Jt Qw Qp Qe : R)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : R),
  sig_pi2 <> 0 ->
  (HDD * JD * JD + HDt * JD * Jt + UwD * JD * Qw + UpD * JD * Qp + UeD * JD * Qe
   + HDt * Jt * JD + Htt * Jt * Jt + UwT * Jt * Qw + UpT * Jt * Qp + UeT * Jt * Qe
   + UwD * Qw * JD + UwT * Qw * Jt + Qww * Qw * Qw + Qwp * Qw * Qp + Qwe * Qw * Qe
   + UpD * Qp * JD + UpT * Qp * Jt + Qwp * Qp * Qw + Qpp * Qp * Qp + Qpe * Qp * Qe
   + UeD * Qe * JD + UeT * Qe * Jt + Qwe * Qe * Qw + Qpe * Qe * Qp + Qee * Qe * Qe
   =
   HDD * JD ^ 2 + Htt * Jt ^ 2 + Qww * Qw ^ 2 + Qpp * Qp ^ 2 + Qee * Qe ^ 2
   + 2 * HDt * JD * Jt + 2 * UwD * JD * Qw + 2 * UpD * JD * Qp + 2 * UeD * JD * Qe
   + 2 * UwT * Jt * Qw + 2 * UpT * Jt * Qp + 2 * UeT * Jt * Qe
   + 2 * Qwp * Qw * Qp + 2 * Qwe * Qw * Qe + 2 * Qpe * Qp * Qe)
  /\
  (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
   let h_w := eta_w * kc_v * rho * delta in
   let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
   let h_eta := eta_f * eps_f in
   (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
   (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) /\
   (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros.
  split.
  - ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion
      eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma H).
Qed.
