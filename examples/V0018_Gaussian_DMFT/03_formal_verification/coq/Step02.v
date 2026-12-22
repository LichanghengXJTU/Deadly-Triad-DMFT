From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (Bbatch N : nat) (eta_w : R) : R :=
  eta_w / (INR Bbatch * sqrt (INR N)).

Definition step02_cpi (Bbatch M : nat) (eta_pi : R) : R :=
  eta_pi / (INR Bbatch * sqrt (INR M)).

Theorem v0018_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (sig_pi k0 psi : R) (rho_b Delta_b ract : R)
         (P : Param3) (j : nat)
         (kc eta_w eta_pi Fbar_w Fbar_pi : R)
         (rho_f Delta_f ract_f psi_f : nat -> R)
         (phi_f : nat -> nat -> R),
     0 < INR N ->
     0 < INR M ->
     0 < INR Bbatch ->
     0 < sig_pi ->
     (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
     (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun q => w_R q - w q) (phi s) +
         gamma * dot N w (phi s_next))) /\
     (k0 * rho_b * Delta_b * (ract / sig_pi ^ 2) * psi =
      k0 * psi * force_pi sig_pi rho_b Delta_b ract) /\
     (sumN Bbatch (fun b => kc * rho_f b * Delta_f b * phi_f b j) =
      kc * sumN Bbatch (fun b => rho_f b * Delta_f b * phi_f b j)) /\
     (sumN Bbatch
        (fun b => k0 * force_pi sig_pi (rho_f b) (Delta_f b) (ract_f b) * psi_f b) =
      k0 * sumN Bbatch
        (fun b => force_pi sig_pi (rho_f b) (Delta_f b) (ract_f b) * psi_f b)) /\
     (p_w P j +
        step02_cw Bbatch N eta_w *
          sumN Bbatch (fun b => kc * rho_f b * Delta_f b * phi_f b j) =
      p_w P j +
        step02_cw Bbatch N eta_w *
          (kc * sumN Bbatch (fun b => rho_f b * Delta_f b * phi_f b j))) /\
     (p_pi P j +
        step02_cpi Bbatch M eta_pi *
          sumN Bbatch
            (fun b => k0 * force_pi sig_pi (rho_f b) (Delta_f b) (ract_f b) * psi_f b) =
      p_pi P j +
        step02_cpi Bbatch M eta_pi *
          (k0 * sumN Bbatch
            (fun b => force_pi sig_pi (rho_f b) (Delta_f b) (ract_f b) * psi_f b))) /\
     (p_mu P j +
        step02_cpi Bbatch M eta_pi * sumN Bbatch (fun _ : nat => (0 : R)) =
      p_mu P j) /\
     (step02_cw Bbatch N eta_w * (INR Bbatch * Fbar_w) =
      sqrt (INR Bbatch) *
        (sqrt (INR Bbatch) * step02_cw Bbatch N eta_w) * Fbar_w) /\
     (step02_cpi Bbatch M eta_pi * (INR Bbatch * Fbar_pi) =
      sqrt (INR Bbatch) *
        (sqrt (INR Bbatch) * step02_cpi Bbatch M eta_pi) * Fbar_pi).
Proof.
  intros Y1 Y2 t1 t2 G N M Bbatch gamma phi w w_R s s_next
         sig_pi k0 psi rho_b Delta_b ract P j kc eta_w eta_pi
         Fbar_w Fbar_pi rho_f Delta_f ract_f psi_f phi_f
         HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hsig0 : sig_pi <> 0) by (intro H; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro H; apply Hsig0; nra).
    unfold force_pi.
    field.
    repeat split; try assumption; try lra; try nra.
  - rewrite <- (sumN_scale_l Bbatch kc
                   (fun b => rho_f b * Delta_f b * phi_f b j)).
    apply sumN_ext.
    intros b Hb.
    ring.
  - rewrite <- (sumN_scale_l Bbatch k0
                   (fun b => force_pi sig_pi (rho_f b) (Delta_f b) (ract_f b) * psi_f b)).
    apply sumN_ext.
    intros b Hb.
    ring.
  - assert (Hs : sumN Bbatch (fun b => kc * rho_f b * Delta_f b * phi_f b j) =
                 kc * sumN Bbatch (fun b => rho_f b * Delta_f b * phi_f b j)).
    { rewrite <- (sumN_scale_l Bbatch kc
                    (fun b => rho_f b * Delta_f b * phi_f b j)).
      apply sumN_ext.
      intros b Hb.
      ring. }
    rewrite Hs.
    reflexivity.
  - assert (Hs : sumN Bbatch
                   (fun b => k0 * force_pi sig_pi (rho_f b) (Delta_f b) (ract_f b) * psi_f b) =
                 k0 * sumN Bbatch
                   (fun b => force_pi sig_pi (rho_f b) (Delta_f b) (ract_f b) * psi_f b)).
    { rewrite <- (sumN_scale_l Bbatch k0
                    (fun b => force_pi sig_pi (rho_f b) (Delta_f b) (ract_f b) * psi_f b)).
      apply sumN_ext.
      intros b Hb.
      ring. }
    rewrite Hs.
    reflexivity.
  - assert (Hz : sumN Bbatch (fun _ : nat => (0 : R)) = 0) by apply sumN_zero.
    rewrite Hz, Rmult_0_r.
    lra.
  - set (cw := step02_cw Bbatch N eta_w).
    set (sB := sqrt (INR Bbatch)).
    assert (HsB : sB * sB = INR Bbatch).
    { unfold sB. apply sqrt_sqrt. lra. }
    rewrite <- HsB.
    ring.
  - set (cpi := step02_cpi Bbatch M eta_pi).
    set (sB := sqrt (INR Bbatch)).
    assert (HsB : sB * sB = INR Bbatch).
    { unfold sB. apply sqrt_sqrt. lra. }
    rewrite <- HsB.
    ring.
Qed.
