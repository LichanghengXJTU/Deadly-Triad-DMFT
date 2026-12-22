From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_Fw (kc gw : nat -> R) : nat -> R :=
  fun b => kc b * gw b.

Definition Step05_Fp (ka gp : nat -> R) : nat -> R :=
  fun b => ka b * gp b.

Definition Step05_Fmu : nat -> R :=
  fun _ => 0.

Definition Step05_Q (B : nat) (K : nat -> nat -> R)
  (Fa Fc : nat -> R) : R :=
  sumN B (fun b => sumN B (fun b' => K b b' * Fa b * Fc b')).

Lemma Step05_Q_zero_right :
  forall (B : nat) (K : nat -> nat -> R) (Fa : nat -> R),
    Step05_Q B K Fa Step05_Fmu = 0.
Proof.
  intros B K Fa.
  unfold Step05_Q.
  transitivity (sumN B (fun _ : nat => 0)).
  - apply sumN_ext; intros b Hb.
    transitivity (sumN B (fun _ : nat => 0)).
    + apply sumN_ext; intros b' Hb'.
      unfold Step05_Fmu.
      ring.
    + apply sumN_zero.
  - apply sumN_zero.
Qed.

Theorem v0115_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (K : nat -> nat -> R)
    (kc ka gw gp : nat -> R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X)
       - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
       - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
      + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
         - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
         - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
         - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
         - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
         - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
         - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
         - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
         - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\ (Step05_Q B K (Step05_Fw kc gw) (Step05_Fw kc gw) =
        sumN B (fun b => sumN B (fun b' =>
          K b b' * (kc b * kc b') * gw b * gw b')))
    /\ (Step05_Q B K (Step05_Fw kc gw) (Step05_Fp ka gp) =
        sumN B (fun b => sumN B (fun b' =>
          K b b' * (kc b * ka b') * gw b * gp b')))
    /\ (Step05_Q B K (Step05_Fp ka gp) (Step05_Fp ka gp) =
        sumN B (fun b => sumN B (fun b' =>
          K b b' * (ka b * ka b') * gp b * gp b')))
    /\ (Step05_Q B K (Step05_Fw kc gw) Step05_Fmu = 0)
    /\ (Step05_Q B K (Step05_Fp ka gp) Step05_Fmu = 0)
    /\ (Step05_Q B K Step05_Fmu Step05_Fmu = 0).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat B K kc ka gw gp.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters
      N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      w_R X Xhat).
  - unfold Step05_Q, Step05_Fw.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros b' Hb'.
    ring.
  - unfold Step05_Q, Step05_Fw, Step05_Fp.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros b' Hb'.
    ring.
  - unfold Step05_Q, Step05_Fp.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros b' Hb'.
    ring.
  - exact (Step05_Q_zero_right B K (Step05_Fw kc gw)).
  - exact (Step05_Q_zero_right B K (Step05_Fp ka gp)).
  - exact (Step05_Q_zero_right B K Step05_Fmu).
Qed.
