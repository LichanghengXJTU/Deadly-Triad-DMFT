From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step05_sumN15 :
  forall (B : nat)
         (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : nat -> R),
    sumN B (fun i : nat =>
      f1 i + f2 i + f3 i + f4 i + f5 i + f6 i + f7 i + f8 i
      + f9 i + f10 i + f11 i + f12 i + f13 i + f14 i + f15 i)
    = sumN B f1 + sumN B f2 + sumN B f3 + sumN B f4 + sumN B f5
      + sumN B f6 + sumN B f7 + sumN B f8 + sumN B f9 + sumN B f10
      + sumN B f11 + sumN B f12 + sumN B f13 + sumN B f14 + sumN B f15.
Proof.
  intros.
  repeat rewrite sumN_plus.
  ring.
Qed.

Lemma step05_sumN6 :
  forall (B : nat) (f1 f2 f3 f4 f5 f6 : nat -> R),
    sumN B (fun i : nat => f1 i + f2 i + f3 i + f4 i + f5 i + f6 i)
    = sumN B f1 + sumN B f2 + sumN B f3 + sumN B f4 + sumN B f5 + sumN B f6.
Proof.
  intros.
  repeat rewrite sumN_plus.
  ring.
Qed.

Theorem v0133_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3)
         (B : nat) (invB : R)
         (hD ht gw gp gm : nat -> R)
         (zD zt lw lp lm kc ka : R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
      = (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X)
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
    ((- (1 / 2)) *
        (invB * sumN B (fun i : nat =>
          (zD * hD i + zt * ht i + lw * gw i + lp * gp i + lm * gm i) ^ 2))
      = (- (1 / 2)) *
        ((invB * sumN B (fun i : nat => hD i * hD i)) * zD ^ 2
         + 2 * (invB * sumN B (fun i : nat => hD i * ht i)) * zD * zt
         + (invB * sumN B (fun i : nat => ht i * ht i)) * zt ^ 2
         + 2 * ((invB * sumN B (fun i : nat => hD i * gw i)) * zD * lw
              + (invB * sumN B (fun i : nat => ht i * gw i)) * zt * lw
              + (invB * sumN B (fun i : nat => hD i * gp i)) * zD * lp
              + (invB * sumN B (fun i : nat => ht i * gp i)) * zt * lp
              + (invB * sumN B (fun i : nat => hD i * gm i)) * zD * lm
              + (invB * sumN B (fun i : nat => ht i * gm i)) * zt * lm)
         + (invB * sumN B (fun i : nat => gw i * gw i)) * lw ^ 2
         + 2 * (invB * sumN B (fun i : nat => gw i * gp i)) * lw * lp
         + 2 * (invB * sumN B (fun i : nat => gw i * gm i)) * lw * lm
         + (invB * sumN B (fun i : nat => gp i * gp i)) * lp ^ 2
         + 2 * (invB * sumN B (fun i : nat => gp i * gm i)) * lp * lm
         + (invB * sumN B (fun i : nat => gm i * gm i)) * lm ^ 2))
    /\
    (invB * sumN B (fun i : nat => (kc * gw i + ka * gp i + ka * gm i) ^ 2)
      = kc ^ 2 * (invB * sumN B (fun i : nat => gw i * gw i))
        + 2 * (kc * ka) * (invB * sumN B (fun i : nat => gw i * gp i))
        + 2 * (kc * ka) * (invB * sumN B (fun i : nat => gw i * gm i))
        + ka ^ 2 * (invB * sumN B (fun i : nat => gp i * gp i))
        + 2 * (ka ^ 2) * (invB * sumN B (fun i : nat => gp i * gm i))
        + ka ^ 2 * (invB * sumN B (fun i : nat => gm i * gm i))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
         B invB hD ht gw gp gm zD zt lw lp lm kc ka.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - assert (Hsq : forall i : nat, (i < B)%nat ->
      (zD * hD i + zt * ht i + lw * gw i + lp * gp i + lm * gm i) ^ 2
      = zD ^ 2 * (hD i * hD i)
        + (2 * zD * zt) * (hD i * ht i)
        + zt ^ 2 * (ht i * ht i)
        + (2 * zD * lw) * (hD i * gw i)
        + (2 * zt * lw) * (ht i * gw i)
        + (2 * zD * lp) * (hD i * gp i)
        + (2 * zt * lp) * (ht i * gp i)
        + (2 * zD * lm) * (hD i * gm i)
        + (2 * zt * lm) * (ht i * gm i)
        + lw ^ 2 * (gw i * gw i)
        + (2 * lw * lp) * (gw i * gp i)
        + (2 * lw * lm) * (gw i * gm i)
        + lp ^ 2 * (gp i * gp i)
        + (2 * lp * lm) * (gp i * gm i)
        + lm ^ 2 * (gm i * gm i)).
    { intros i Hi. ring. }
    assert (Hinner :
      invB * sumN B (fun i : nat =>
        (zD * hD i + zt * ht i + lw * gw i + lp * gp i + lm * gm i) ^ 2)
      = ((invB * sumN B (fun i : nat => hD i * hD i)) * zD ^ 2
         + 2 * (invB * sumN B (fun i : nat => hD i * ht i)) * zD * zt
         + (invB * sumN B (fun i : nat => ht i * ht i)) * zt ^ 2
         + 2 * ((invB * sumN B (fun i : nat => hD i * gw i)) * zD * lw
              + (invB * sumN B (fun i : nat => ht i * gw i)) * zt * lw
              + (invB * sumN B (fun i : nat => hD i * gp i)) * zD * lp
              + (invB * sumN B (fun i : nat => ht i * gp i)) * zt * lp
              + (invB * sumN B (fun i : nat => hD i * gm i)) * zD * lm
              + (invB * sumN B (fun i : nat => ht i * gm i)) * zt * lm)
         + (invB * sumN B (fun i : nat => gw i * gw i)) * lw ^ 2
         + 2 * (invB * sumN B (fun i : nat => gw i * gp i)) * lw * lp
         + 2 * (invB * sumN B (fun i : nat => gw i * gm i)) * lw * lm
         + (invB * sumN B (fun i : nat => gp i * gp i)) * lp ^ 2
         + 2 * (invB * sumN B (fun i : nat => gp i * gm i)) * lp * lm
         + (invB * sumN B (fun i : nat => gm i * gm i)) * lm ^ 2)).
    { rewrite (sumN_ext B
        (fun i : nat =>
          (zD * hD i + zt * ht i + lw * gw i + lp * gp i + lm * gm i) ^ 2)
        (fun i : nat =>
          zD ^ 2 * (hD i * hD i)
          + (2 * zD * zt) * (hD i * ht i)
          + zt ^ 2 * (ht i * ht i)
          + (2 * zD * lw) * (hD i * gw i)
          + (2 * zt * lw) * (ht i * gw i)
          + (2 * zD * lp) * (hD i * gp i)
          + (2 * zt * lp) * (ht i * gp i)
          + (2 * zD * lm) * (hD i * gm i)
          + (2 * zt * lm) * (ht i * gm i)
          + lw ^ 2 * (gw i * gw i)
          + (2 * lw * lp) * (gw i * gp i)
          + (2 * lw * lm) * (gw i * gm i)
          + lp ^ 2 * (gp i * gp i)
          + (2 * lp * lm) * (gp i * gm i)
          + lm ^ 2 * (gm i * gm i))
        Hsq).
      rewrite step05_sumN15.
      repeat rewrite sumN_scale_l.
      ring. }
    rewrite Hinner. reflexivity.
  - assert (Hsq2 : forall i : nat, (i < B)%nat ->
      (kc * gw i + ka * gp i + ka * gm i) ^ 2
      = kc ^ 2 * (gw i * gw i)
        + (2 * kc * ka) * (gw i * gp i)
        + (2 * kc * ka) * (gw i * gm i)
        + ka ^ 2 * (gp i * gp i)
        + (2 * ka ^ 2) * (gp i * gm i)
        + ka ^ 2 * (gm i * gm i)).
    { intros i Hi. ring. }
    assert (Hinner2 :
      invB * sumN B (fun i : nat => (kc * gw i + ka * gp i + ka * gm i) ^ 2)
      = kc ^ 2 * (invB * sumN B (fun i : nat => gw i * gw i))
        + 2 * (kc * ka) * (invB * sumN B (fun i : nat => gw i * gp i))
        + 2 * (kc * ka) * (invB * sumN B (fun i : nat => gw i * gm i))
        + ka ^ 2 * (invB * sumN B (fun i : nat => gp i * gp i))
        + 2 * (ka ^ 2) * (invB * sumN B (fun i : nat => gp i * gm i))
        + ka ^ 2 * (invB * sumN B (fun i : nat => gm i * gm i))).
    { rewrite (sumN_ext B
        (fun i : nat => (kc * gw i + ka * gp i + ka * gm i) ^ 2)
        (fun i : nat =>
          kc ^ 2 * (gw i * gw i)
          + (2 * kc * ka) * (gw i * gp i)
          + (2 * kc * ka) * (gw i * gm i)
          + ka ^ 2 * (gp i * gp i)
          + (2 * ka ^ 2) * (gp i * gm i)
          + ka ^ 2 * (gm i * gm i))
        Hsq2).
      rewrite step05_sumN6.
      repeat rewrite sumN_scale_l.
      ring. }
    exact Hinner2.
Qed.
