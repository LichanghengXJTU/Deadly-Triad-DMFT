From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0037_step05_grouped_order_parameters :
  forall
    (Jw Jp Jm Jeta Fw Fp Fm Feta
     Hww Hwp Hwm Hweta Hpp Hpm Hpeta Hmm Hmeta Hetaeta
     Uww Uwp Uwm Uweta Upw Upp Upm Upeta
     Umw Ump Umm Umeta Uetaw Uetap Uetam Uetaeta
     Qww Qwp Qwm Qweta Qpp Qpm Qpeta Qmm Qmeta Qetaeta
     S_kin
     kc_v ka_v epsf_mult fG_w fG_pi fG_mu fG_eta
     qww qwp qwm qweta qpp qpm qpeta qmm qmeta qetaeta
     eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp gamma : R),
    (S_kin + (
        Jw^2 * Hww
        + Jp^2 * Hpp
        + Jm^2 * Hmm
        + Jeta^2 * Hetaeta
        + 2 * Jw * Jp * Hwp
        + 2 * Jw * Jm * Hwm
        + 2 * Jw * Jeta * Hweta
        + 2 * Jp * Jm * Hpm
        + 2 * Jp * Jeta * Hpeta
        + 2 * Jm * Jeta * Hmeta
        + 2 * (Jw * (Uww * Fw + Uwp * Fp + Uwm * Fm + Uweta * Feta)
             + Jp * (Upw * Fw + Upp * Fp + Upm * Fm + Upeta * Feta)
             + Jm * (Umw * Fw + Ump * Fp + Umm * Fm + Umeta * Feta)
             + Jeta * (Uetaw * Fw + Uetap * Fp + Uetam * Fm + Uetaeta * Feta))
        + Qww * Fw^2
        + Qpp * Fp^2
        + Qmm * Fm^2
        + Qetaeta * Feta^2
        + 2 * Qwp * Fw * Fp
        + 2 * Qwm * Fw * Fm
        + 2 * Qweta * Fw * Feta
        + 2 * Qpm * Fp * Fm
        + 2 * Qpeta * Fp * Feta
        + 2 * Qmeta * Fm * Feta)
     = S_kin + (
        Jw * (Jw * Hww + Jp * Hwp + Jm * Hwm + Jeta * Hweta)
        + Jp * (Jp * Hpp + Jw * Hwp + Jm * Hpm + Jeta * Hpeta)
        + Jm * (Jm * Hmm + Jw * Hwm + Jp * Hpm + Jeta * Hmeta)
        + Jeta * (Jeta * Hetaeta + Jw * Hweta + Jp * Hpeta + Jm * Hmeta)
        + 2 * (Jw * (Uww * Fw + Uwp * Fp + Uwm * Fm + Uweta * Feta)
             + Jp * (Upw * Fw + Upp * Fp + Upm * Fm + Upeta * Feta)
             + Jm * (Umw * Fw + Ump * Fp + Umm * Fm + Umeta * Feta)
             + Jeta * (Uetaw * Fw + Uetap * Fp + Uetam * Fm + Uetaeta * Feta))
        + Fw * (Fw * Qww + Fp * Qwp + Fm * Qwm + Feta * Qweta)
        + Fp * (Fp * Qpp + Fw * Qwp + Fm * Qpm + Feta * Qpeta)
        + Fm * (Fm * Qmm + Fw * Qwm + Fp * Qpm + Feta * Qmeta)
        + Feta * (Feta * Qetaeta + Fw * Qweta + Fp * Qpeta + Fm * Qmeta)))
    /\
    (qww * (kc_v * fG_w)^2
     + 2 * qwp * (kc_v * fG_w) * (ka_v * fG_pi)
     + 2 * qwm * (kc_v * fG_w) * fG_mu
     + 2 * qweta * (kc_v * fG_w) * (epsf_mult * fG_eta)
     + qpp * (ka_v * fG_pi)^2
     + 2 * qpm * (ka_v * fG_pi) * fG_mu
     + 2 * qpeta * (ka_v * fG_pi) * (epsf_mult * fG_eta)
     + qmm * fG_mu^2
     + 2 * qmeta * fG_mu * (epsf_mult * fG_eta)
     + qetaeta * (epsf_mult * fG_eta)^2
     =
     kc_v^2 * qww * fG_w^2
     + 2 * kc_v * ka_v * qwp * fG_w * fG_pi
     + 2 * kc_v * qwm * fG_w * fG_mu
     + 2 * kc_v * epsf_mult * qweta * fG_w * fG_eta
     + ka_v^2 * qpp * fG_pi^2
     + 2 * ka_v * qpm * fG_pi * fG_mu
     + 2 * ka_v * epsf_mult * qpeta * fG_pi * fG_eta
     + qmm * fG_mu^2
     + 2 * epsf_mult * qmeta * fG_mu * fG_eta
     + epsf_mult^2 * qetaeta * fG_eta^2)
    /\
    (sig_pi2 <> 0 ->
       ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s))^2
        = eta_f^2 * ((i_sp - f_sp)^2
                     + 2 * gamma * rho * f_s * (i_sp - f_sp)
                     + gamma^2 * rho^2 * f_s^2)))
    /\
    (sig_pi2 <> 0 ->
       (((eta_w * kc_v * rho * delta)
         * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)))
        = (eta_w * eta_f
           * (kc_v * rho * delta * (i_sp - f_sp)
              + gamma * kc_v * rho^2 * delta * f_s))))
    /\
    (sig_pi2 <> 0 ->
       (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act)
         * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
        = (eta_pi * eta_f / sig_pi2)
          * (ka_v * rho * delta * R_act * (i_sp - f_sp)
             + gamma * ka_v * rho^2 * delta * R_act * f_s))).
Proof.
  intros.
  repeat split.
  - ring.
  - ring.
  - intros Hsig. ring.
  - intros Hsig. ring.
  - intros Hsig. field; exact Hsig.
Qed.
