From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0109_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3)
         (nB : nat) (kc ka : R)
         (Kww Kwp Kpw Kpp : Mat) (Gw Gpi : Vec),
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
    (sumN nB (fun b : nat =>
       sumN nB (fun b' : nat =>
         Kww b b' * ((kc * Gw b) * (kc * Gw b')) +
         Kwp b b' * ((kc * Gw b) * (ka * Gpi b')) +
         Kpw b b' * ((ka * Gpi b) * (kc * Gw b')) +
         Kpp b b' * ((ka * Gpi b) * (ka * Gpi b'))))
     =
     kc * kc * sumN nB (fun b : nat =>
       sumN nB (fun b' : nat => Kww b b' * (Gw b * Gw b'))) +
     kc * ka * sumN nB (fun b : nat =>
       sumN nB (fun b' : nat => Kwp b b' * (Gw b * Gpi b'))) +
     ka * kc * sumN nB (fun b : nat =>
       sumN nB (fun b' : nat => Kpw b b' * (Gpi b * Gw b'))) +
     ka * ka * sumN nB (fun b : nat =>
       sumN nB (fun b' : nat => Kpp b b' * (Gpi b * Gpi b')))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
         nB kc ka Kww Kwp Kpw Kpp Gw Gpi.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
             w_R X Xhat).
  - assert (Hinner : forall b : nat,
        sumN nB (fun b' : nat =>
          Kww b b' * ((kc * Gw b) * (kc * Gw b')) +
          Kwp b b' * ((kc * Gw b) * (ka * Gpi b')) +
          Kpw b b' * ((ka * Gpi b) * (kc * Gw b')) +
          Kpp b b' * ((ka * Gpi b) * (ka * Gpi b'))) =
        kc * kc * sumN nB (fun b' : nat => Kww b b' * (Gw b * Gw b')) +
        kc * ka * sumN nB (fun b' : nat => Kwp b b' * (Gw b * Gpi b')) +
        ka * kc * sumN nB (fun b' : nat => Kpw b b' * (Gpi b * Gw b')) +
        ka * ka * sumN nB (fun b' : nat => Kpp b b' * (Gpi b * Gpi b'))).
    { intros b.
      repeat rewrite sumN_plus.
      assert (HA :
        sumN nB (fun b' : nat => Kww b b' * ((kc * Gw b) * (kc * Gw b'))) =
        sumN nB (fun b' : nat =>
          (kc * kc) * (Kww b b' * (Gw b * Gw b')))).
      { apply sumN_ext. intros i Hi. ring. }
      assert (HB :
        sumN nB (fun b' : nat => Kwp b b' * ((kc * Gw b) * (ka * Gpi b'))) =
        sumN nB (fun b' : nat =>
          (kc * ka) * (Kwp b b' * (Gw b * Gpi b')))).
      { apply sumN_ext. intros i Hi. ring. }
      assert (HC :
        sumN nB (fun b' : nat => Kpw b b' * ((ka * Gpi b) * (kc * Gw b'))) =
        sumN nB (fun b' : nat =>
          (ka * kc) * (Kpw b b' * (Gpi b * Gw b')))).
      { apply sumN_ext. intros i Hi. ring. }
      assert (HD :
        sumN nB (fun b' : nat => Kpp b b' * ((ka * Gpi b) * (ka * Gpi b'))) =
        sumN nB (fun b' : nat =>
          (ka * ka) * (Kpp b b' * (Gpi b * Gpi b')))).
      { apply sumN_ext. intros i Hi. ring. }
      rewrite HA, HB, HC, HD.
      repeat rewrite sumN_scale_l.
      ring.
    }
    transitivity
      (sumN nB (fun b : nat =>
         kc * kc * sumN nB (fun b' : nat => Kww b b' * (Gw b * Gw b')) +
         kc * ka * sumN nB (fun b' : nat => Kwp b b' * (Gw b * Gpi b')) +
         ka * kc * sumN nB (fun b' : nat => Kpw b b' * (Gpi b * Gw b')) +
         ka * ka * sumN nB (fun b' : nat => Kpp b b' * (Gpi b * Gpi b')))).
    { apply sumN_ext. intros b Hb. exact (Hinner b). }
    repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    ring.
Qed.
