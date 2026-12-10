From Coq Require Import Reals Lra.
Open Scope R_scope.

Definition v0016_step05_scompact_inner
  (g1 g2 fw fp fm fe h11 h12 h22
   uw1 uw2 up1 up2 um1 um2 ue1 ue2
   qww qwp qwm qwe qpp qpm qpe qmm qme qee : R) : R :=
  g1 * (h11 * g1 + h12 * g2 + uw1 * fw + up1 * fp + um1 * fm + ue1 * fe) +
  g2 * (h12 * g1 + h22 * g2 + uw2 * fw + up2 * fp + um2 * fm + ue2 * fe) +
  fw * (uw1 * g1 + uw2 * g2 + qww * fw + qwp * fp + qwm * fm + qwe * fe) +
  fp * (up1 * g1 + up2 * g2 + qwp * fw + qpp * fp + qpm * fm + qpe * fe) +
  fm * (um1 * g1 + um2 * g2 + qwm * fw + qpm * fp + qmm * fm + qme * fe) +
  fe * (ue1 * g1 + ue2 * g2 + qwe * fw + qpe * fp + qme * fm + qee * fe).

Definition v0016_step05_sgrouped_inner
  (g1 g2 fw fp fm fe h11 h12 h22
   uw1 uw2 up1 up2 um1 um2 ue1 ue2
   qww qwp qwm qwe qpp qpm qpe qmm qme qee : R) : R :=
  h11 * g1 ^ 2 + 2 * h12 * g1 * g2 + h22 * g2 ^ 2 +
  2 * uw1 * g1 * fw + 2 * uw2 * g2 * fw +
  2 * up1 * g1 * fp + 2 * up2 * g2 * fp +
  2 * um1 * g1 * fm + 2 * um2 * g2 * fm +
  2 * ue1 * g1 * fe + 2 * ue2 * g2 * fe +
  qww * fw ^ 2 + qpp * fp ^ 2 + qmm * fm ^ 2 + qee * fe ^ 2 +
  2 * qwp * fw * fp + 2 * qwm * fw * fm + 2 * qwe * fw * fe +
  2 * qpm * fp * fm + 2 * qpe * fp * fe + 2 * qme * fm * fe.

Definition v0016_step05_scompact
  (g1 g2 fw fp fm fe h11 h12 h22
   uw1 uw2 up1 up2 um1 um2 ue1 ue2
   qww qwp qwm qwe qpp qpm qpe qmm qme qee : R) : R :=
  - (1 / 2) * v0016_step05_scompact_inner g1 g2 fw fp fm fe h11 h12 h22
      uw1 uw2 up1 up2 um1 um2 ue1 ue2 qww qwp qwm qwe qpp qpm qpe qmm qme qee.

Definition v0016_step05_sgrouped
  (g1 g2 fw fp fm fe h11 h12 h22
   uw1 uw2 up1 up2 um1 um2 ue1 ue2
   qww qwp qwm qwe qpp qpm qpe qmm qme qee : R) : R :=
  - (1 / 2) * v0016_step05_sgrouped_inner g1 g2 fw fp fm fe h11 h12 h22
      uw1 uw2 up1 up2 um1 um2 ue1 ue2 qww qwp qwm qwe qpp qpm qpe qmm qme qee.

Lemma v0016_step05_sgrouping_core :
  forall (g1 g2 fw fp fm fe h11 h12 h22
          uw1 uw2 up1 up2 um1 um2 ue1 ue2
          qww qwp qwm qwe qpp qpm qpe qmm qme qee : R),
    v0016_step05_scompact_inner g1 g2 fw fp fm fe h11 h12 h22
      uw1 uw2 up1 up2 um1 um2 ue1 ue2 qww qwp qwm qwe qpp qpm qpe qmm qme qee =
    v0016_step05_sgrouped_inner g1 g2 fw fp fm fe h11 h12 h22
      uw1 uw2 up1 up2 um1 um2 ue1 ue2 qww qwp qwm qwe qpp qpm qpe qmm qme qee.
Proof.
  intros.
  unfold v0016_step05_scompact_inner, v0016_step05_sgrouped_inner.
  ring.
Qed.

Lemma v0016_step05_scompact_eq :
  forall (g1 g2 fw fp fm fe h11 h12 h22
          uw1 uw2 up1 up2 um1 um2 ue1 ue2
          qww qwp qwm qwe qpp qpm qpe qmm qme qee : R),
    v0016_step05_scompact g1 g2 fw fp fm fe h11 h12 h22
      uw1 uw2 up1 up2 um1 um2 ue1 ue2 qww qwp qwm qwe qpp qpm qpe qmm qme qee =
    v0016_step05_sgrouped g1 g2 fw fp fm fe h11 h12 h22
      uw1 uw2 up1 up2 um1 um2 ue1 ue2 qww qwp qwm qwe qpp qpm qpe qmm qme qee.
Proof.
  intros.
  unfold v0016_step05_scompact, v0016_step05_sgrouped.
  rewrite v0016_step05_sgrouping_core.
  reflexivity.
Qed.

Definition v0016_step05_qsub
  (gw gp gm epsf kc ka km
   qww qwp qwm qwe qpp qpm qpe qmm qme qee : R) : R :=
  qww * (kc * gw) ^ 2 +
  qpp * (ka * gp) ^ 2 +
  qmm * (km * gm) ^ 2 +
  qee * epsf ^ 2 +
  2 * qwp * (kc * gw) * (ka * gp) +
  2 * qwm * (kc * gw) * (km * gm) +
  2 * qwe * (kc * gw) * epsf +
  2 * qpm * (ka * gp) * (km * gm) +
  2 * qpe * (ka * gp) * epsf +
  2 * qme * (km * gm) * epsf.

Definition v0016_step05_qfactored
  (gw gp gm epsf kc ka km
   qww qwp qwm qwe qpp qpm qpe qmm qme qee : R) : R :=
  kc ^ 2 * qww * gw ^ 2 +
  ka ^ 2 * qpp * gp ^ 2 +
  km ^ 2 * qmm * gm ^ 2 +
  qee * epsf ^ 2 +
  2 * kc * ka * qwp * gw * gp +
  2 * kc * km * qwm * gw * gm +
  2 * kc * epsf * qwe * gw +
  2 * ka * km * qpm * gp * gm +
  2 * ka * epsf * qpe * gp +
  2 * km * epsf * qme * gm.

Lemma v0016_step05_q_blocks :
  forall (gw gp gm epsf kc ka km
          qww qwp qwm qwe qpp qpm qpe qmm qme qee : R),
    v0016_step05_qsub gw gp gm epsf kc ka km
      qww qwp qwm qwe qpp qpm qpe qmm qme qee =
    v0016_step05_qfactored gw gp gm epsf kc ka km
      qww qwp qwm qwe qpp qpm qpe qmm qme qee.
Proof.
  intros.
  unfold v0016_step05_qsub, v0016_step05_qfactored.
  ring.
Qed.

Theorem v0016_step05_grouped_order_parameters :
  forall (g1 g2 fw fp fm fe h11 h12 h22
          uw1 uw2 up1 up2 um1 um2 ue1 ue2
          qww qwp qwm qwe qpp qpm qpe qmm qme qee
          gw gp gm epsf kc ka km
          eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act
          i_sp f_s f_sp gamma : R),
    sig_pi2 <> 0 ->
    (v0016_step05_scompact g1 g2 fw fp fm fe h11 h12 h22
       uw1 uw2 up1 up2 um1 um2 ue1 ue2
       qww qwp qwm qwe qpp qpm qpe qmm qme qee =
     v0016_step05_sgrouped g1 g2 fw fp fm fe h11 h12 h22
       uw1 uw2 up1 up2 um1 um2 ue1 ue2
       qww qwp qwm qwe qpp qpm qpe qmm qme qee) /\
    (v0016_step05_qsub gw gp gm epsf kc ka km
       qww qwp qwm qwe qpp qpm qpe qmm qme qee =
     v0016_step05_qfactored gw gp gm epsf kc ka km
       qww qwp qwm qwe qpp qpm qpe qmm qme qee) /\
    (((eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2 =
       (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
     (((eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))) =
       (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) /\
     ((((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))) =
       (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros.
  repeat split.
  - apply v0016_step05_scompact_eq.
  - apply v0016_step05_q_blocks.
  - ring.
  - ring.
  - unfold Rdiv.
    ring.
Qed.
