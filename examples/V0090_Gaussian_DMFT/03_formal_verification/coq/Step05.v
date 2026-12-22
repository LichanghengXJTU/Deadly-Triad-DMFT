From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step05_sumN_three :
  forall (n : nat) (f g h : nat -> R),
    sumN n (fun i => f i + g i + h i) =
    sumN n f + sumN n g + sumN n h.
Proof.
  intros n f g h.
  rewrite sumN_plus.
  rewrite sumN_plus.
  ring.
Qed.

Lemma step05_inner_quad_scale :
  forall (n : nat) (f g h : nat -> R)
         (K C L : nat -> nat -> R) (i : nat),
    sumN n (fun j =>
      f i * f j * K i j
      + 2 * (f i * g j * C i j)
      + h i * h j * L i j)
    =
    f i * sumN n (fun j => f j * K i j)
    + 2 * (f i * sumN n (fun j => g j * C i j))
    + h i * sumN n (fun j => h j * L i j).
Proof.
  intros n f g h K C L i.
  rewrite (step05_sumN_three n
    (fun j => f i * f j * K i j)
    (fun j => 2 * (f i * g j * C i j))
    (fun j => h i * h j * L i j)).
  assert (H1 : sumN n (fun j => f i * f j * K i j) =
               f i * sumN n (fun j => f j * K i j)).
  { rewrite <- (sumN_scale_l n (f i) (fun j => f j * K i j)).
    apply sumN_ext; intros j Hj; ring. }
  assert (H2 : sumN n (fun j => 2 * (f i * g j * C i j)) =
               2 * (f i * sumN n (fun j => g j * C i j))).
  { replace (2 * (f i * sumN n (fun j => g j * C i j)))
      with ((2 * f i) * sumN n (fun j => g j * C i j)) by ring.
    rewrite <- (sumN_scale_l n (2 * f i) (fun j => g j * C i j)).
    apply sumN_ext; intros j Hj; ring. }
  assert (H3 : sumN n (fun j => h i * h j * L i j) =
               h i * sumN n (fun j => h j * L i j)).
  { rewrite <- (sumN_scale_l n (h i) (fun j => h j * L i j)).
    apply sumN_ext; intros j Hj; ring. }
  rewrite H1, H2, H3.
  reflexivity.
Qed.

Theorem v0090_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (K C L : nat -> nat -> R) (kc ka : nat -> R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\
    (sumN B (fun b => sumN B (fun bp =>
         kc b * kc bp * K b bp
       + 2 * (kc b * ka bp * C b bp)
       + ka b * ka bp * L b bp))
     =
     sumN B (fun b => kc b * sumN B (fun bp => kc bp * K b bp))
     + 2 * sumN B (fun b => kc b * sumN B (fun bp => ka bp * C b bp))
     + sumN B (fun b => ka b * sumN B (fun bp => ka bp * L b bp))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat B K C L kc ka.
  split.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - assert (Hscaled :
        sumN B (fun b => sumN B (fun bp =>
           kc b * kc bp * K b bp
         + 2 * (kc b * ka bp * C b bp)
         + ka b * ka bp * L b bp))
        =
        sumN B (fun b =>
           kc b * sumN B (fun bp => kc bp * K b bp)
         + 2 * (kc b * sumN B (fun bp => ka bp * C b bp))
         + ka b * sumN B (fun bp => ka bp * L b bp))).
    { apply sumN_ext; intros b Hb.
      exact (step05_inner_quad_scale B kc ka ka K C L b). }
    rewrite Hscaled.
    rewrite (step05_sumN_three B
      (fun b => kc b * sumN B (fun bp => kc bp * K b bp))
      (fun b => 2 * (kc b * sumN B (fun bp => ka bp * C b bp)))
      (fun b => ka b * sumN B (fun bp => ka bp * L b bp))).
    rewrite <- (sumN_scale_l B 2
      (fun b => kc b * sumN B (fun bp => ka bp * C b bp))).
    reflexivity.
Qed.
