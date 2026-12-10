From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition v0013_step05_s_compact
  (Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme jw jp jm je : R) : R :=
  Kww * (jw * jw) + Kpp * (jp * jp) + Kmm * (jm * jm) + Kee * (je * je) +
  (2 * Kwp) * (jw * jp) + (2 * Kwm) * (jw * jm) + (2 * Kwe) * (jw * je) +
  (2 * Kpm) * (jp * jm) + (2 * Kpe) * (jp * je) + (2 * Kme) * (jm * je).

Definition v0013_step05_s_grouped
  (Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme
   Qww Qpp HDD Htt Qwp UwD UwT UpD UpT HDt : R) : R :=
  Kww * Qww + Kpp * Qpp + Kmm * HDD + Kee * Htt +
  (2 * Kwp) * Qwp + (2 * Kwm) * UwD + (2 * Kwe) * UwT +
  (2 * Kpm) * UpD + (2 * Kpe) * UpT + (2 * Kme) * HDt.

Definition v0013_step05_q_base (Fw Fp Fe : R) : R :=
  Fw * Fw + 2 * Fw * Fp + Fp * Fp + 2 * Fw * Fe + 2 * Fp * Fe + Fe * Fe.

Definition v0013_step05_q_scaled (kc ka epsf Gw Gpi : R) : R :=
  kc * kc * (Gw * Gw) + 2 * kc * ka * (Gw * Gpi) +
  ka * ka * (Gpi * Gpi) + 2 * kc * epsf * Gw +
  2 * ka * epsf * Gpi + epsf * epsf.

Definition v0013_step05_eps_f (i_sp f_sp gamma rho f_s : R) : R :=
  (i_sp - f_sp) + gamma * rho * f_s.

Definition v0013_step05_h_w (vw kc_v rho delta : R) : R :=
  vw * kc_v * rho * delta.

Definition v0013_step05_h_pi
  (vpi sig_pi2 ka_v rho delta R_act : R) : R :=
  (vpi / sig_pi2) * ka_v * rho * delta * R_act.

Definition v0013_step05_h_eta
  (vf i_sp f_sp gamma rho f_s : R) : R :=
  vf * v0013_step05_eps_f i_sp f_sp gamma rho f_s.

Definition v0013_step05_eta_sq_rhs
  (vf i_sp f_sp gamma rho f_s : R) : R :=
  (vf * vf) *
    ((i_sp - f_sp) * (i_sp - f_sp) +
     2 * gamma * rho * f_s * (i_sp - f_sp) +
     (gamma * gamma) * (rho * rho) * (f_s * f_s)).

Definition v0013_step05_weta_rhs
  (vw vf kc_v rho delta i_sp f_sp gamma f_s : R) : R :=
  (vw * vf) *
    (kc_v * rho * delta * (i_sp - f_sp) +
     gamma * kc_v * (rho * rho) * delta * f_s).

Definition v0013_step05_pieta_rhs
  (vpi vf sig_pi2 ka_v rho delta R_act i_sp f_sp gamma f_s : R) : R :=
  ((vpi * vf) / sig_pi2) *
    (ka_v * rho * delta * R_act * (i_sp - f_sp) +
     gamma * ka_v * (rho * rho) * delta * R_act * f_s).

Theorem v0013_step05_grouped_order_parameters :
  forall
    (Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme
     jw jp jm je Qww Qpp HDD Htt Qwp UwD UwT UpD UpT HDt
     S_kin kc ka epsf Gw Gpi
     vw vpi vf sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : R),
    sig_pi2 <> 0 ->
    Qww = jw * jw ->
    Qpp = jp * jp ->
    HDD = jm * jm ->
    Htt = je * je ->
    Qwp = jw * jp ->
    UwD = jw * jm ->
    UwT = jw * je ->
    UpD = jp * jm ->
    UpT = jp * je ->
    HDt = jm * je ->
    (v0013_step05_q_base (kc * Gw) (ka * Gpi) epsf =
     v0013_step05_q_scaled kc ka epsf Gw Gpi) /\
    (v0013_step05_h_eta vf i_sp f_sp gamma rho f_s *
     v0013_step05_h_eta vf i_sp f_sp gamma rho f_s =
     v0013_step05_eta_sq_rhs vf i_sp f_sp gamma rho f_s) /\
    (v0013_step05_h_w vw kc_v rho delta *
     v0013_step05_h_eta vf i_sp f_sp gamma rho f_s =
     v0013_step05_weta_rhs vw vf kc_v rho delta i_sp f_sp gamma f_s) /\
    (v0013_step05_h_pi vpi sig_pi2 ka_v rho delta R_act *
     v0013_step05_h_eta vf i_sp f_sp gamma rho f_s =
     v0013_step05_pieta_rhs vpi vf sig_pi2 ka_v rho delta R_act i_sp f_sp gamma f_s) /\
    (v0013_step05_s_compact Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme jw jp jm je =
     v0013_step05_s_grouped Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme
       Qww Qpp HDD Htt Qwp UwD UwT UpD UpT HDt) /\
    (S_kin - (1 / 2) *
       v0013_step05_s_compact Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme jw jp jm je =
     S_kin - (1 / 2) *
       v0013_step05_s_grouped Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme
         Qww Qpp HDD Htt Qwp UwD UwT UpD UpT HDt).
Proof.
  intros Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme
         jw jp jm je Qww Qpp HDD Htt Qwp UwD UwT UpD UpT HDt
         S_kin kc ka epsf Gw Gpi
         vw vpi vf sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma
         Hsig Hqww Hqpp Hhdd Hhtt Hqwp Huwd Huwt Hupd Haupt Hhdt.
  repeat split.
  - unfold v0013_step05_q_base, v0013_step05_q_scaled. ring.
  - unfold v0013_step05_h_eta, v0013_step05_eps_f, v0013_step05_eta_sq_rhs. ring.
  - unfold v0013_step05_h_w, v0013_step05_h_eta, v0013_step05_eps_f, v0013_step05_weta_rhs. ring.
  - unfold v0013_step05_h_pi, v0013_step05_h_eta, v0013_step05_eps_f, v0013_step05_pieta_rhs. field; lra.
  - unfold v0013_step05_s_compact, v0013_step05_s_grouped. rewrite Hqww, Hqpp, Hhdd, Hhtt, Hqwp, Huwd, Huwt, Hupd, Haupt, Hhdt. reflexivity.
  - unfold v0013_step05_s_compact, v0013_step05_s_grouped. rewrite Hqww, Hqpp, Hhdd, Hhtt, Hqwp, Huwd, Huwt, Hupd, Haupt, Hhdt. reflexivity.
Qed.
