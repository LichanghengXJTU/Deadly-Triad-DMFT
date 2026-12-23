From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_p3_of_p4 (X : Param4) : Param3 :=
  mkParam3 (p4_w X) (p4_pi X) (p4_mu X).

Definition step05_eps_f (i_sp f_s f_sp gamma rho : R) : R :=
  (i_sp - f_sp) + gamma * rho * f_s.

Definition step05_h_w (eta_w kc rho dlt : R) : R :=
  eta_w * kc * rho * dlt.

Definition step05_h_pi (eta_pi sig_pi2 ka rho dlt R_act : R) : R :=
  eta_pi / sig_pi2 * ka * rho * dlt * R_act.

Definition step05_h_eta (eta_f eps_f : R) : R :=
  eta_f * eps_f.

Lemma step05_sumN_bilinear_scale :
  forall (n : nat) (c d : R) (K : nat -> nat -> R) (f g : nat -> R),
    sumN n (fun i => sumN n (fun j => K i j * (c * f i) * (d * g j))) =
    (c * d) * sumN n (fun i => sumN n (fun j => K i j * f i * g j)).
Proof.
  intros n c d K f g.
  assert (H :
    sumN n (fun i => sumN n (fun j => K i j * (c * f i) * (d * g j))) =
    sumN n (fun i => (c * d) * sumN n (fun j => K i j * f i * g j))).
  { apply sumN_ext; intros i Hi.
    rewrite <- (sumN_scale_l n (c * d) (fun j => K i j * f i * g j)).
    apply sumN_ext; intros j Hj.
    ring. }
  rewrite H.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Theorem v0153_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param4)
         (Bbatch : nat) (Kbatch : nat -> nat -> R) (Gw Gpi : nat -> R)
         (kc ka : R)
         (eta_w eta_pi eta_f sig_pi2 rho dlt R_act i_sp f_s f_sp gamma_eta : R)
         (Hsig : sig_pi2 <> 0),
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (step05_p3_of_p4 X) (step05_p3_of_p4 Xhat) =
      (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R
           (p_w (step05_p3_of_p4 X))
       - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
           (p_w (step05_p3_of_p4 X)) (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X))
       - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2)
           (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X)))
    + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R
           (p_w (step05_p3_of_p4 X)) (p_w (step05_p3_of_p4 Xhat))
       - (cw * Fw) * ytau * r_wtau N M KB inv_sM
           (p_w (step05_p3_of_p4 Xhat)) (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X))
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R
           (p_w (step05_p3_of_p4 X)) (p_pi (step05_p3_of_p4 Xhat))
       - (cpi * Fpi) * ytau * r_pitau M KB inv_sM
           (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X)) (p_pi (step05_p3_of_p4 Xhat))
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R
           (p_w (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 Xhat))
       - (cmu * Fmu) * ytau * r_mutau M KB inv_sM
           (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 Xhat)))
    + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB)
           (p_w (step05_p3_of_p4 Xhat)) (p_w (step05_p3_of_p4 Xhat))
       - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB)
           (p_pi (step05_p3_of_p4 Xhat)) (p_pi (step05_p3_of_p4 Xhat))
       - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB)
           (p_mu (step05_p3_of_p4 Xhat)) (p_mu (step05_p3_of_p4 Xhat))
       - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
           (p_w (step05_p3_of_p4 Xhat)) (p_pi (step05_p3_of_p4 Xhat))
       - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
           (p_w (step05_p3_of_p4 Xhat)) (p_mu (step05_p3_of_p4 Xhat))
       - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
           (p_pi (step05_p3_of_p4 Xhat)) (p_mu (step05_p3_of_p4 Xhat)))
    /\
    sumN Bbatch (fun b =>
      sumN Bbatch (fun b' =>
        Kbatch b b' * (kc * Gw b) * (kc * Gw b'))) =
      kc ^ 2 * sumN Bbatch (fun b =>
        sumN Bbatch (fun b' => Kbatch b b' * Gw b * Gw b'))
    /\
    sumN Bbatch (fun b =>
      sumN Bbatch (fun b' =>
        Kbatch b b' * (kc * Gw b) * (ka * Gpi b'))) =
      kc * ka * sumN Bbatch (fun b =>
        sumN Bbatch (fun b' => Kbatch b b' * Gw b * Gpi b'))
    /\
    sumN Bbatch (fun b =>
      sumN Bbatch (fun b' =>
        Kbatch b b' * (ka * Gpi b) * (ka * Gpi b'))) =
      ka ^ 2 * sumN Bbatch (fun b =>
        sumN Bbatch (fun b' => Kbatch b b' * Gpi b * Gpi b'))
    /\
    step05_h_eta eta_f (step05_eps_f i_sp f_s f_sp gamma_eta rho) ^ 2 =
      eta_f ^ 2 * ((i_sp - f_sp) ^ 2 + 2 * gamma_eta * rho * f_s * (i_sp - f_sp) +
        gamma_eta ^ 2 * rho ^ 2 * f_s ^ 2)
    /\
    step05_h_w eta_w kc rho dlt * step05_h_eta eta_f (step05_eps_f i_sp f_s f_sp gamma_eta rho) =
      eta_w * eta_f * (kc * rho * dlt * (i_sp - f_sp) + gamma_eta * kc * rho ^ 2 * dlt * f_s)
    /\
    step05_h_pi eta_pi sig_pi2 ka rho dlt R_act * step05_h_eta eta_f (step05_eps_f i_sp f_s f_sp gamma_eta rho) =
      eta_pi * eta_f / sig_pi2 * (ka * rho * dlt * R_act * (i_sp - f_sp) +
        gamma_eta * ka * rho ^ 2 * dlt * R_act * f_s).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat Bbatch Kbatch Gw Gpi kc ka
         eta_w eta_pi eta_f sig_pi2 rho dlt R_act i_sp f_s f_sp gamma_eta Hsig.
  pose proof (eq38_learned_4sector_coupled_second_moment_expansion
                eta_w eta_pi eta_f sig_pi2 kc ka rho dlt R_act i_sp f_s f_sp gamma_eta Hsig) as H38.
  simpl in H38.
  destruct H38 as [H38a [H38b H38c]].
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma
             cpi Fpi cmu Fmu ytau inv_sM w_R
             (step05_p3_of_p4 X) (step05_p3_of_p4 Xhat)).
  - rewrite step05_sumN_bilinear_scale; ring.
  - rewrite step05_sumN_bilinear_scale; ring.
  - rewrite step05_sumN_bilinear_scale; ring.
  - unfold step05_h_eta, step05_eps_f; exact H38a.
  - unfold step05_h_w, step05_h_eta, step05_eps_f; exact H38b.
  - unfold step05_h_pi, step05_h_eta, step05_eps_f; exact H38c.
Qed.
