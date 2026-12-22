From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_trunc (X : Param4) : Param3 :=
  mkParam3 (p4_w X) (p4_pi X) (p4_mu X).

Definition step05_F (kc ka Gw Gpi epsf_q : R) : nat -> R :=
  fun i =>
    match i with
    | 0%nat => kc * Gw
    | 1%nat => ka * Gpi
    | _ => epsf_q
    end.

Definition step05_Q (Mww Mwp Mpp Mwe Mpe Mee : R) : nat -> nat -> R :=
  fun i j =>
    match i with
    | 0%nat =>
        match j with
        | 0%nat => Mww
        | 1%nat => Mwp
        | _ => Mwe
        end
    | 1%nat =>
        match j with
        | 0%nat => Mwp
        | 1%nat => Mpp
        | _ => Mpe
        end
    | _ =>
        match j with
        | 0%nat => Mwe
        | 1%nat => Mpe
        | _ => Mee
        end
    end.

Definition step05_ga_rhs (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param4) : R :=
  (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w (step05_trunc X))
   - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
       (p_w (step05_trunc X)) (p_pi (step05_trunc X)) (p_mu (step05_trunc X))
   - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2)
       (p_pi (step05_trunc X)) (p_mu (step05_trunc X)))
  + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R
         (p_w (step05_trunc X)) (p_w (step05_trunc Xhat))
     - (cw * Fw) * ytau * r_wtau N M KB inv_sM
         (p_w (step05_trunc Xhat)) (p_pi (step05_trunc X)) (p_mu (step05_trunc X))
     - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R
         (p_w (step05_trunc X)) (p_pi (step05_trunc Xhat))
     - (cpi * Fpi) * ytau * r_pitau M KB inv_sM
         (p_pi (step05_trunc X)) (p_mu (step05_trunc X)) (p_pi (step05_trunc Xhat))
     - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R
         (p_w (step05_trunc X)) (p_mu (step05_trunc Xhat))
     - (cmu * Fmu) * ytau * r_mutau M KB inv_sM
         (p_pi (step05_trunc X)) (p_mu (step05_trunc X)) (p_mu (step05_trunc Xhat)))
  + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB)
         (p_w (step05_trunc Xhat)) (p_w (step05_trunc Xhat))
     - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB)
         (p_pi (step05_trunc Xhat)) (p_pi (step05_trunc Xhat))
     - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB)
         (p_mu (step05_trunc Xhat)) (p_mu (step05_trunc Xhat))
     - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
         (p_w (step05_trunc Xhat)) (p_pi (step05_trunc Xhat))
     - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
         (p_w (step05_trunc Xhat)) (p_mu (step05_trunc Xhat))
     - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
         (p_pi (step05_trunc Xhat)) (p_mu (step05_trunc Xhat))).

Theorem v0004_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param4)
         (Mww Mwp Mpp Mwe Mpe Mee kc ka Gw Gpi epsf_q : R)
         (eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp gamma2 : R),
    sig_pi2 <> 0 ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
                       (step05_trunc X) (step05_trunc Xhat)
     = step05_ga_rhs N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)
    /\
    (sumN 3%nat (fun i =>
       sumN 3%nat (fun j =>
         step05_Q Mww Mwp Mpp Mwe Mpe Mee i j *
         step05_F kc ka Gw Gpi epsf_q i *
         step05_F kc ka Gw Gpi epsf_q j))
     =
     Mww * kc^2 * Gw^2
     + 2 * Mwp * kc * ka * Gw * Gpi
     + Mpp * ka^2 * Gpi^2
     + 2 * Mwe * kc * Gw * epsf_q
     + 2 * Mpe * ka * Gpi * epsf_q
     + Mee * epsf_q^2)
    /\
    (let eps_f := (i_sp - f_sp) + gamma2 * rho * f_s in
     let h_w := eta_w * kc * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka * rho * delta * R_act in
     let h_eta := eta_f * eps_f in
     (h_eta^2 = eta_f^2 * ((i_sp - f_sp)^2 + 2 * gamma2 * rho * f_s * (i_sp - f_sp) + gamma2^2 * rho^2 * f_s^2)) /\
     (h_w * h_eta = (eta_w * eta_f) * (kc * rho * delta * (i_sp - f_sp) + gamma2 * kc * rho^2 * delta * f_s)) /\
     (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka * rho * delta * R_act * (i_sp - f_sp) + gamma2 * ka * rho^2 * delta * R_act * f_s))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
         Mww Mwp Mpp Mwe Mpe Mee kc ka Gw Gpi epsf_q
         eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp gamma2 Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - unfold step05_ga_rhs.
    exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R (step05_trunc X) (step05_trunc Xhat)).
  - unfold step05_Q, step05_F.
    simpl.
    ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion eta_w eta_pi eta_f sig_pi2 kc ka rho delta R_act i_sp f_s f_sp gamma2 Hsig).
Qed.
