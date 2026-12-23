From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_Q (Qww Qwp Qpp Qwm Qpm Qmm : R) : Mat :=
  fun i j =>
    match i with
    | O =>
        match j with
        | O => Qww
        | S O => Qwp
        | _ => Qwm
        end
    | S O =>
        match j with
        | O => Qwp
        | S O => Qpp
        | _ => Qpm
        end
    | _ =>
        match j with
        | O => Qwm
        | S O => Qpm
        | _ => Qmm
        end
    end.

Definition step05_F (kc ka Gw Gpi Gmu : R) : Vec :=
  fun i =>
    match i with
    | O => kc * Gw
    | S O => ka * Gpi
    | _ => Gmu
    end.

Theorem v0160_step05_grouped_order_parameters
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3)
  (Qww Qwp Qpp Qwm Qpm Qmm kc ka Gw Gpi Gmu : R) :
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X)
      - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
      - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X))
    + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
       - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
       - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
       - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
    + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
       - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
       - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
       - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
       - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
       - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
  sumN 3 (fun i => sumN 3 (fun j =>
      step05_Q Qww Qwp Qpp Qwm Qpm Qmm i j *
      step05_F kc ka Gw Gpi Gmu i *
      step05_F kc ka Gw Gpi Gmu j)) =
    Qww * (kc ^ 2 * Gw ^ 2)
    + Qpp * (ka ^ 2 * Gpi ^ 2)
    + Qmm * (Gmu ^ 2)
    + 2 * Qwp * (kc * ka * Gw * Gpi)
    + 2 * Qwm * (kc * Gw * Gmu)
    + 2 * Qpm * (ka * Gpi * Gmu).
Proof.
  split.
  - exact (eq11_S_GA_grouped_by_order_parameters
      N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - unfold step05_Q, step05_F; cbn [sumN]; ring.
Qed.
