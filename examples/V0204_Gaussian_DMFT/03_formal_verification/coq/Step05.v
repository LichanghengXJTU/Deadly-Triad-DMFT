From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05V0204_z (x : R) : Vec :=
  fun j : nat => match j with O => 1 | _ => x end.

Definition Step05V0204_H (B : nat) (invB : R) (x y : nat -> R) : R :=
  invB * sumN B (fun b : nat => dot 2 (Step05V0204_z (x b)) (Step05V0204_z (y b))).

Definition Step05V0204_Qww (B : nat) (invB : R) (kc Gw : nat -> R) : R :=
  invB * sumN B (fun b : nat => (kc b * Gw b) ^ 2).

Definition Step05V0204_Qwp (B : nat) (invB : R) (kc ka Gw Gp : nat -> R) : R :=
  invB * sumN B (fun b : nat => kc b * ka b * Gw b * Gp b).

Definition Step05V0204_Qpp (B : nat) (invB : R) (ka Gp : nat -> R) : R :=
  invB * sumN B (fun b : nat => (ka b * Gp b) ^ 2).

Definition Step05V0204_Qtotal (B : nat) (invB : R) (kc ka Gw Gp : nat -> R) : R :=
  invB * sumN B (fun b : nat => (kc b * Gw b + ka b * Gp b) ^ 2).

Definition Step05V0204_U (B : nat) (invB : R) (F : nat -> R) (x : nat -> R) (j : nat) : R :=
  invB * sumN B (fun b : nat => F b * Step05V0204_z (x b) j).

Theorem v0204_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (invB : R) (x y : nat -> R)
    (kc ka Gw Gp : nat -> R) (Fmu_b : nat -> R),
    (forall b : nat, (b < B)%nat -> Fmu_b b = 0) ->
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
    /\
    (Step05V0204_H B invB x y = Step05V0204_H B invB y x)
    /\
    (Step05V0204_Qww B invB kc Gw +
       2 * Step05V0204_Qwp B invB kc ka Gw Gp +
       Step05V0204_Qpp B invB ka Gp =
     Step05V0204_Qtotal B invB kc ka Gw Gp)
    /\
    (forall j : nat, Step05V0204_U B invB Fmu_b x j = 0).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat B invB x y kc ka Gw Gp Fmu_b Hzero.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
             w_R X Xhat).
  - unfold Step05V0204_H.
    assert (Hs :
      sumN B (fun b : nat => dot 2 (Step05V0204_z (x b)) (Step05V0204_z (y b))) =
      sumN B (fun b : nat => dot 2 (Step05V0204_z (y b)) (Step05V0204_z (x b)))).
    { apply sumN_ext.
      intros b Hb.
      unfold dot.
      apply sumN_ext.
      intros j Hj.
      ring. }
    rewrite Hs.
    reflexivity.
  - unfold Step05V0204_Qww, Step05V0204_Qwp, Step05V0204_Qpp, Step05V0204_Qtotal.
    assert (Hsum :
      sumN B (fun b : nat => (kc b * Gw b + ka b * Gp b) ^ 2) =
      sumN B (fun b : nat => (kc b * Gw b) ^ 2) +
      2 * sumN B (fun b : nat => kc b * ka b * Gw b * Gp b) +
      sumN B (fun b : nat => (ka b * Gp b) ^ 2)).
    { transitivity
        (sumN B (fun b : nat =>
          ((kc b * Gw b) ^ 2 + 2 * (kc b * ka b * Gw b * Gp b)) +
          (ka b * Gp b) ^ 2)).
      - apply sumN_ext.
        intros b Hb.
        ring.
      - rewrite sumN_plus.
        rewrite sumN_plus.
        rewrite sumN_scale_l.
        reflexivity. }
    rewrite Hsum.
    ring.
  - intros j.
    unfold Step05V0204_U.
    assert (Htmp :
      sumN B (fun b : nat => Fmu_b b * Step05V0204_z (x b) j) = 0).
    { transitivity (sumN B (fun _ : nat => 0)).
      - apply sumN_ext.
        intros b Hb.
        rewrite (Hzero b Hb).
        ring.
      - apply sumN_zero. }
    rewrite Htmp.
    ring.
Qed.
