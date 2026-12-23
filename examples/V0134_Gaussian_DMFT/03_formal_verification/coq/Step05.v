From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_Qhat (B : nat) (f g : nat -> R) (K : nat -> nat -> R) : R :=
  sumN B (fun b => sumN B (fun b' => f b * g b' * K b b')).

Lemma step05_Qhat_scale_lr :
  forall (B : nat) (a c : R) (f g : nat -> R) (K : nat -> nat -> R),
    step05_Qhat B (fun b => a * f b) (fun b => c * g b) K =
    a * c * step05_Qhat B f g K.
Proof.
  intros B a c f g K.
  unfold step05_Qhat.
  transitivity
    (sumN B (fun b => (a * f b) * sumN B (fun b' => (c * g b') * K b b'))).
  { apply sumN_ext; intros b Hb.
    transitivity (sumN B (fun b' => (a * f b) * ((c * g b') * K b b'))).
    - apply sumN_ext; intros b' Hb'. ring.
    - apply sumN_scale_l. }
  transitivity
    (sumN B (fun b => (a * f b) * (c * sumN B (fun b' => g b' * K b b')))).
  { apply sumN_ext; intros b Hb.
    assert (Hc : sumN B (fun b' => (c * g b') * K b b') =
                 c * sumN B (fun b' => g b' * K b b')).
    { transitivity (sumN B (fun b' => c * (g b' * K b b'))).
      - apply sumN_ext; intros b' Hb'. ring.
      - apply sumN_scale_l. }
    rewrite Hc. reflexivity. }
  transitivity
    (sumN B (fun b => (a * c) * (f b * sumN B (fun b' => g b' * K b b')))).
  { apply sumN_ext; intros b Hb. ring. }
  rewrite sumN_scale_l.
  assert (Houter : sumN B (fun b => f b * sumN B (fun b' => g b' * K b b')) =
                   sumN B (fun b => sumN B (fun b' => f b * g b' * K b b'))).
  { apply sumN_ext; intros b Hb.
    transitivity (sumN B (fun b' => f b * (g b' * K b b'))).
    - symmetry. apply sumN_scale_l.
    - apply sumN_ext; intros b' Hb'. ring. }
  rewrite Houter.
  reflexivity.
Qed.

Theorem v0134_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3)
         (B : nat) (kc ka : R)
         (Gw Gpi : nat -> R) (K : nat -> nat -> R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\ (step05_Qhat B (fun b => kc * Gw b) (fun b => kc * Gw b) K =
          kc ^ 2 * step05_Qhat B Gw Gw K)
    /\ (step05_Qhat B (fun b => kc * Gw b) (fun b => ka * Gpi b) K =
          (kc * ka) * step05_Qhat B Gw Gpi K)
    /\ (step05_Qhat B (fun b => ka * Gpi b) (fun b => ka * Gpi b) K =
          ka ^ 2 * step05_Qhat B Gpi Gpi K)
    /\ (step05_Qhat B (fun b => kc * Gw b) (fun b => kc * Gw b) K
          + 2 * step05_Qhat B (fun b => kc * Gw b) (fun b => ka * Gpi b) K
          + step05_Qhat B (fun b => ka * Gpi b) (fun b => ka * Gpi b) K =
        kc ^ 2 * step05_Qhat B Gw Gw K
          + 2 * (kc * ka) * step05_Qhat B Gw Gpi K
          + ka ^ 2 * step05_Qhat B Gpi Gpi K).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat B kc ka Gw Gpi K.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - rewrite step05_Qhat_scale_lr. ring.
  - rewrite step05_Qhat_scale_lr. ring.
  - rewrite step05_Qhat_scale_lr. ring.
  - repeat rewrite step05_Qhat_scale_lr. ring.
Qed.
