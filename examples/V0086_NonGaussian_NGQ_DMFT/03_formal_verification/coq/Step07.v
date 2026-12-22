From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0086_ngq_step07_kernel_span_projection :
  forall (Nw Npi Samp : nat) (inv_sNw inv_sNpi : R)
         (Phi Psi : Mat)
         (c_w c_pi : nat -> R)
         (w theta_pi : Vec),
    (forall j, (j < Nw)%nat ->
       w j = inv_sNw * sumN Samp (fun a : nat => c_w a * Phi a j)) ->
    (forall k, (k < Npi)%nat ->
       theta_pi k = inv_sNpi * sumN Samp (fun a : nat => c_pi a * Psi a k)) ->
    forall s : nat, (s < Samp)%nat ->
      (inv_sNw * dot Nw w (fun j : nat => Phi s j)
       = sumN Samp (fun a : nat => gram_from_Phi Nw (inv_sNw * inv_sNw) Phi a s * c_w a))
      /\
      (inv_sNpi * dot Npi theta_pi (fun k : nat => Psi s k)
       = sumN Samp (fun a : nat => gram_from_Phi Npi (inv_sNpi * inv_sNpi) Psi a s * c_pi a)).
Proof.
  intros Nw Npi Samp inv_sNw inv_sNpi Phi Psi c_w c_pi w theta_pi Hw Hpi s Hs.
  repeat match goal with |- _ /\ _ => split end.
  - unfold dot.
    assert (H1 : sumN Nw (fun j : nat => w j * Phi s j) =
                 sumN Nw (fun j : nat =>
                   (inv_sNw * sumN Samp (fun a : nat => c_w a * Phi a j)) * Phi s j)).
    { apply sumN_ext; intros j Hj; rewrite (Hw j Hj); reflexivity. }
    rewrite H1.
    assert (H2 : sumN Nw (fun j : nat =>
                   (inv_sNw * sumN Samp (fun a : nat => c_w a * Phi a j)) * Phi s j) =
                 sumN Nw (fun j : nat =>
                   inv_sNw * (sumN Samp (fun a : nat => c_w a * Phi a j) * Phi s j))).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite H2.
    rewrite (sumN_scale_l Nw inv_sNw
      (fun j : nat => sumN Samp (fun a : nat => c_w a * Phi a j) * Phi s j)).
    replace (inv_sNw * (inv_sNw *
               sumN Nw (fun j : nat =>
                 sumN Samp (fun a : nat => c_w a * Phi a j) * Phi s j)))
      with ((inv_sNw * inv_sNw) *
               sumN Nw (fun j : nat =>
                 sumN Samp (fun a : nat => c_w a * Phi a j) * Phi s j))
      by ring.
    assert (H3 : sumN Nw (fun j : nat =>
                   (sumN Samp (fun a : nat => c_w a * Phi a j)) * Phi s j) =
                 sumN Nw (fun j : nat =>
                   sumN Samp (fun a : nat => (c_w a * Phi a j) * Phi s j))).
    { apply sumN_ext; intros j Hj.
      rewrite <- (sumN_scale_r Samp (Phi s j) (fun a : nat => c_w a * Phi a j)).
      reflexivity. }
    rewrite H3.
    rewrite (sumN_comm Nw Samp (fun j a : nat => (c_w a * Phi a j) * Phi s j)).
    rewrite <- (sumN_scale_l Samp (inv_sNw * inv_sNw)
      (fun a : nat => sumN Nw (fun j : nat => (c_w a * Phi a j) * Phi s j))).
    apply sumN_ext; intros a Ha.
    assert (H4 : sumN Nw (fun j : nat => (c_w a * Phi a j) * Phi s j) =
                 sumN Nw (fun j : nat => c_w a * (Phi a j * Phi s j))).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite H4.
    rewrite (sumN_scale_l Nw (c_w a) (fun j : nat => Phi a j * Phi s j)).
    assert (Hk : gram_from_Phi Nw (inv_sNw * inv_sNw) Phi a s =
                 (inv_sNw * inv_sNw) *
                 sumN Nw (fun j : nat => Phi a j * Phi s j)).
    { unfold gram_from_Phi. apply Rmult_eq_compat_l. apply sumN_ext; intros j Hj; reflexivity. }
    rewrite Hk.
    ring.
  - unfold dot.
    assert (H1p : sumN Npi (fun k : nat => theta_pi k * Psi s k) =
                  sumN Npi (fun k : nat =>
                    (inv_sNpi * sumN Samp (fun a : nat => c_pi a * Psi a k)) * Psi s k)).
    { apply sumN_ext; intros k Hk; rewrite (Hpi k Hk); reflexivity. }
    rewrite H1p.
    assert (H2p : sumN Npi (fun k : nat =>
                    (inv_sNpi * sumN Samp (fun a : nat => c_pi a * Psi a k)) * Psi s k) =
                  sumN Npi (fun k : nat =>
                    inv_sNpi * (sumN Samp (fun a : nat => c_pi a * Psi a k) * Psi s k))).
    { apply sumN_ext; intros k Hk; ring. }
    rewrite H2p.
    rewrite (sumN_scale_l Npi inv_sNpi
      (fun k : nat => sumN Samp (fun a : nat => c_pi a * Psi a k) * Psi s k)).
    replace (inv_sNpi * (inv_sNpi *
               sumN Npi (fun k : nat =>
                 sumN Samp (fun a : nat => c_pi a * Psi a k) * Psi s k)))
      with ((inv_sNpi * inv_sNpi) *
               sumN Npi (fun k : nat =>
                 sumN Samp (fun a : nat => c_pi a * Psi a k) * Psi s k))
      by ring.
    assert (H3p : sumN Npi (fun k : nat =>
                    (sumN Samp (fun a : nat => c_pi a * Psi a k)) * Psi s k) =
                  sumN Npi (fun k : nat =>
                    sumN Samp (fun a : nat => (c_pi a * Psi a k) * Psi s k))).
    { apply sumN_ext; intros k Hk.
      rewrite <- (sumN_scale_r Samp (Psi s k) (fun a : nat => c_pi a * Psi a k)).
      reflexivity. }
    rewrite H3p.
    rewrite (sumN_comm Npi Samp (fun k a : nat => (c_pi a * Psi a k) * Psi s k)).
    rewrite <- (sumN_scale_l Samp (inv_sNpi * inv_sNpi)
      (fun a : nat => sumN Npi (fun k : nat => (c_pi a * Psi a k) * Psi s k))).
    apply sumN_ext; intros a Ha.
    assert (H4p : sumN Npi (fun k : nat => (c_pi a * Psi a k) * Psi s k) =
                  sumN Npi (fun k : nat => c_pi a * (Psi a k * Psi s k))).
    { apply sumN_ext; intros k Hk; ring. }
    rewrite H4p.
    rewrite (sumN_scale_l Npi (c_pi a) (fun k : nat => Psi a k * Psi s k)).
    assert (Hkp : gram_from_Phi Npi (inv_sNpi * inv_sNpi) Psi a s =
                  (inv_sNpi * inv_sNpi) *
                  sumN Npi (fun k : nat => Psi a k * Psi s k)).
    { unfold gram_from_Phi. apply Rmult_eq_compat_l. apply sumN_ext; intros k Hk; reflexivity. }
    rewrite Hkp.
    ring.
Qed.
