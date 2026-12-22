From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_HDD (N : nat) (KB : KernelBlocks)
  (inv_sN gamma yD : R) (w_R : Vec) (X : Param3) : R :=
  yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X).

Definition step05_HDt (N M : nat) (KB : KernelBlocks)
  (inv_sN inv_sM gamma yD ytau : R) (w_R : Vec) (X : Param3) : R :=
  yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
    (p_w X) (p_pi X) (p_mu X).

Definition step05_Htt (M : nat) (KB : KernelBlocks)
  (inv_sM ytau : R) (X : Param3) : R :=
  ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X).

Definition step05_UwD (N : nat) (KB : KernelBlocks)
  (cw Fw inv_sN gamma yD : R) (w_R : Vec) (X Xhat : Param3) : R :=
  (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat).

Definition step05_Uwt (N M : nat) (KB : KernelBlocks)
  (cw Fw inv_sM ytau : R) (X Xhat : Param3) : R :=
  (cw * Fw) * ytau * r_wtau N M KB inv_sM
    (p_w Xhat) (p_pi X) (p_mu X).

Definition step05_UpD (N M : nat) (KB : KernelBlocks)
  (cpi Fpi inv_sN gamma yD : R) (w_R : Vec) (X Xhat : Param3) : R :=
  (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat).

Definition step05_Upt (M : nat) (KB : KernelBlocks)
  (cpi Fpi inv_sM ytau : R) (X Xhat : Param3) : R :=
  (cpi * Fpi) * ytau * r_pitau M KB inv_sM
    (p_pi X) (p_mu X) (p_pi Xhat).

Definition step05_UmD (N M : nat) (KB : KernelBlocks)
  (cmu Fmu inv_sN gamma yD : R) (w_R : Vec) (X Xhat : Param3) : R :=
  (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat).

Definition step05_Umt (M : nat) (KB : KernelBlocks)
  (cmu Fmu inv_sM ytau : R) (X Xhat : Param3) : R :=
  (cmu * Fmu) * ytau * r_mutau M KB inv_sM
    (p_pi X) (p_mu X) (p_mu Xhat).

Definition step05_Qww (N : nat) (KB : KernelBlocks)
  (cw Fw : R) (X Xhat : Param3) : R :=
  cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat).

Definition step05_Qpp (M : nat) (KB : KernelBlocks)
  (cpi Fpi : R) (X Xhat : Param3) : R :=
  cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat).

Definition step05_Qmm (M : nat) (KB : KernelBlocks)
  (cmu Fmu : R) (X Xhat : Param3) : R :=
  cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat).

Definition step05_Qwp (N M : nat) (KB : KernelBlocks)
  (cw Fw cpi Fpi : R) (X Xhat : Param3) : R :=
  cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
    (p_w Xhat) (p_pi Xhat).

Definition step05_Qwm (N M : nat) (KB : KernelBlocks)
  (cw Fw cmu Fmu : R) (X Xhat : Param3) : R :=
  cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
    (p_w Xhat) (p_mu Xhat).

Definition step05_Qpm (M : nat) (KB : KernelBlocks)
  (cpi Fpi cmu Fmu : R) (X Xhat : Param3) : R :=
  cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
    (p_pi Xhat) (p_mu Xhat).

Definition step05_grouped_action
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) : R :=
  - (1 / 2) *
    ( step05_HDD N KB inv_sN gamma yD w_R X
      + 2 * step05_HDt N M KB inv_sN inv_sM gamma yD ytau w_R X
      + step05_Htt M KB inv_sM ytau X
      + 2 * ( step05_UwD N KB cw Fw inv_sN gamma yD w_R X Xhat
            + step05_Uwt N M KB cw Fw inv_sM ytau X Xhat
            + step05_UpD N M KB cpi Fpi inv_sN gamma yD w_R X Xhat
            + step05_Upt M KB cpi Fpi inv_sM ytau X Xhat
            + step05_UmD N M KB cmu Fmu inv_sN gamma yD w_R X Xhat
            + step05_Umt M KB cmu Fmu inv_sM ytau X Xhat )
      + step05_Qww N KB cw Fw X Xhat
      + step05_Qpp M KB cpi Fpi X Xhat
      + step05_Qmm M KB cmu Fmu X Xhat
      + 2 * ( step05_Qwp N M KB cw Fw cpi Fpi X Xhat
            + step05_Qwm N M KB cw Fw cmu Fmu X Xhat
            + step05_Qpm M KB cpi Fpi cmu Fmu X Xhat )
    ).

Theorem v0042_step05_grouped_order_parameters
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3)
  (nbatch : nat) (kc ka : R) (Gw Gp : nat -> R) :
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
    w_R X Xhat =
    step05_grouped_action N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      w_R X Xhat
  /\
  sumN nbatch (fun n => (kc * Gw n + ka * Gp n) ^ 2) =
    kc ^ 2 * sumN nbatch (fun n => (Gw n) ^ 2) +
    2 * kc * ka * sumN nbatch (fun n => Gw n * Gp n) +
    ka ^ 2 * sumN nbatch (fun n => (Gp n) ^ 2).
Proof.
  split.
  - rewrite (eq11_S_GA_grouped_by_order_parameters
      N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      w_R X Xhat).
    unfold step05_grouped_action,
      step05_HDD, step05_HDt, step05_Htt,
      step05_UwD, step05_Uwt, step05_UpD, step05_Upt,
      step05_UmD, step05_Umt,
      step05_Qww, step05_Qpp, step05_Qmm,
      step05_Qwp, step05_Qwm, step05_Qpm.
    field.
  - transitivity
      (sumN nbatch (fun n =>
        kc ^ 2 * (Gw n) ^ 2 +
        (2 * kc * ka) * (Gw n * Gp n) +
        ka ^ 2 * (Gp n) ^ 2)).
    + apply sumN_ext; intros i Hi; ring.
    + rewrite sumN_plus.
      rewrite sumN_plus.
      repeat rewrite sumN_scale_l.
      ring.
Qed.
