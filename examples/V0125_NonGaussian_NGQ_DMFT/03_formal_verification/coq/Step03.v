From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step03_global (N M : nat) (ii : R) (Pcur Pnext Phat : Param3) : R :=
  ii * dot N (p_w Phat) (fun j => p_w Pnext j - p_w Pcur j)
  + ii * dot M (p_pi Phat) (fun j => p_pi Pnext j - p_pi Pcur j)
  + ii * dot M (p_mu Phat) (fun j => p_mu Pnext j - p_mu Pcur j).

Definition step03_full_b
  (N M B : nat) (ii gamma b_mu eta_w eta_pi sig_pi2 sN sM : R)
  (Fhat Fcur Fnext inext rho Delta Dhat reward That tau fstar Ract : nat -> R)
  (phi phiP psi : nat -> Vec)
  (Pcur Phat : Param3) (b : nat) : R :=
  ii * Fhat b * (Fnext b - inext b - gamma * rho b * Fcur b)
  + ii * Dhat b * (Delta b - reward b
        - gamma * dot N (p_w Pcur) (phiP b) / sN
        + dot N (p_w Pcur) (phi b) / sN)
  + ii * That b * (tau b - b_mu
        - dot M (p_mu Pcur) (psi b) / sM
        + dot M (p_pi Pcur) (psi b) / sM)
  - ii * (eta_w / (INR B * sN)) * Fcur b * rho b * Delta b
      * dot N (p_w Phat) (phi b)
  - ii * (eta_pi / (INR B * sM * sig_pi2)) * fstar b * rho b * Delta b * Ract b
      * dot M (p_pi Phat) (psi b).

Definition step03_kin_b
  (ii gamma b_mu : R)
  (Fhat Fcur Fnext inext rho Delta Dhat reward That tau : nat -> R) (b : nat) : R :=
  ii * Fhat b * (Fnext b - inext b - gamma * rho b * Fcur b)
  + ii * Dhat b * (Delta b - reward b)
  + ii * That b * (tau b - b_mu).

Definition step03_feat_b
  (N M B : nat) (ii gamma eta_w eta_pi sig_pi2 sN sM : R)
  (Dhat That Fcur rho Delta fstar Ract : nat -> R)
  (phi phiP psi : nat -> Vec)
  (Pcur Phat : Param3) (b : nat) : R :=
  dot N (fun j => (((- ii * gamma) / sN) * Dhat b) * p_w Pcur j) (phiP b)
  + dot N (fun j => (((ii / sN) * Dhat b) * p_w Pcur j)
                   - ((((ii * eta_w) / (INR B * sN)) * Fcur b * rho b * Delta b)
                        * p_w Phat j)) (phi b)
  + dot M (fun j => (((ii / sM) * That b) * (p_pi Pcur j - p_mu Pcur j))
                   - ((((ii * eta_pi) / (INR B * sM * sig_pi2)) * fstar b * rho b
                         * Delta b * Ract b) * p_pi Phat j)) (psi b).

Lemma step03_dot_scale_l :
  forall (N : nat) (c : R) (u v : Vec),
    dot N (fun j => c * u j) v = c * dot N u v.
Proof.
  intros N c u v.
  unfold dot.
  rewrite <- (sumN_scale_l N c (fun j => u j * v j)).
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step03_dot_lin_comb :
  forall (N : nat) (c d : R) (u v w : Vec),
    dot N (fun j => c * u j - d * v j) w =
    c * dot N u w - d * dot N v w.
Proof.
  intros N c d u v w.
  unfold dot.
  transitivity (sumN N (fun j => c * (u j * w j) - d * (v j * w j))).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_minus.
    rewrite (sumN_scale_l N c (fun j => u j * w j)).
    rewrite (sumN_scale_l N d (fun j => v j * w j)).
    ring.
Qed.

Lemma step03_dot_scaled_sub_minus :
  forall (N : nat) (c d : R) (u v w r : Vec),
    dot N (fun j => c * (u j - v j) - d * w j) r =
    c * (dot N u r - dot N v r) - d * dot N w r.
Proof.
  intros N c d u v w r.
  unfold dot.
  transitivity (sumN N (fun j => c * (u j * r j) - c * (v j * r j) - d * (w j * r j))).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_minus.
    rewrite sumN_minus.
    rewrite (sumN_scale_l N c (fun j => u j * r j)).
    rewrite (sumN_scale_l N c (fun j => v j * r j)).
    rewrite (sumN_scale_l N d (fun j => w j * r j)).
    ring.
Qed.

Theorem v0125_ngq_step03_fourier_trace_split :
  forall (N M B : nat) (ii gamma b_mu eta_w eta_pi sig_pi2 sN sM : R)
         (Fhat Fcur Fnext inext rho Delta Dhat reward That tau fstar Ract : nat -> R)
         (phi phiP psi : nat -> Vec)
         (Pcur Pnext Phat : Param3)
         (HsN : sN <> 0) (HsM : sM <> 0)
         (HB_nz : INR B <> 0) (Hsig_nz : sig_pi2 <> 0),
    sumN B (fun b =>
      step03_full_b N M B ii gamma b_mu eta_w eta_pi sig_pi2 sN sM
        Fhat Fcur Fnext inext rho Delta Dhat reward That tau fstar Ract
        phi phiP psi Pcur Phat b)
    + step03_global N M ii Pcur Pnext Phat
    =
    (sumN B (fun b =>
       step03_kin_b ii gamma b_mu
         Fhat Fcur Fnext inext rho Delta Dhat reward That tau b)
     + step03_global N M ii Pcur Pnext Phat)
    + sumN B (fun b =>
       step03_feat_b N M B ii gamma eta_w eta_pi sig_pi2 sN sM
         Dhat That Fcur rho Delta fstar Ract
         phi phiP psi Pcur Phat b).
Proof.
  intros N M B ii gamma b_mu eta_w eta_pi sig_pi2 sN sM
         Fhat Fcur Fnext inext rho Delta Dhat reward That tau fstar Ract
         phi phiP psi Pcur Pnext Phat HsN HsM HB_nz Hsig_nz.
  assert (HBN : INR B * sN <> 0).
  { intro H0. apply Rmult_integral in H0. destruct H0 as [H0 | H0].
    - apply HB_nz; exact H0.
    - apply HsN; exact H0. }
  assert (HBM : INR B * sM <> 0).
  { intro H0. apply Rmult_integral in H0. destruct H0 as [H0 | H0].
    - apply HB_nz; exact H0.
    - apply HsM; exact H0. }
  assert (HBNM : INR B * sM * sig_pi2 <> 0).
  { intro H0. apply Rmult_integral in H0. destruct H0 as [H0 | H0].
    - apply Rmult_integral in H0. destruct H0 as [H0 | H0].
      + apply HB_nz; exact H0.
      + apply HsM; exact H0.
    - apply Hsig_nz; exact H0. }
  assert (Hsum :
    sumN B (fun b =>
      step03_full_b N M B ii gamma b_mu eta_w eta_pi sig_pi2 sN sM
        Fhat Fcur Fnext inext rho Delta Dhat reward That tau fstar Ract
        phi phiP psi Pcur Phat b)
    =
    sumN B (fun b =>
      step03_kin_b ii gamma b_mu
        Fhat Fcur Fnext inext rho Delta Dhat reward That tau b
      + step03_feat_b N M B ii gamma eta_w eta_pi sig_pi2 sN sM
          Dhat That Fcur rho Delta fstar Ract
          phi phiP psi Pcur Phat b)).
  { apply sumN_ext. intros b Hb.
    unfold step03_full_b, step03_kin_b, step03_feat_b.
    repeat rewrite step03_dot_scaled_sub_minus.
    repeat rewrite step03_dot_lin_comb.
    repeat rewrite step03_dot_scale_l.
    field; repeat split; assumption. }
  rewrite Hsum.
  rewrite sumN_plus.
  set (SA := sumN B (fun b => step03_kin_b ii gamma b_mu Fhat Fcur Fnext inext rho Delta Dhat reward That tau b)).
  set (SF := sumN B (fun b => step03_feat_b N M B ii gamma eta_w eta_pi sig_pi2 sN sM Dhat That Fcur rho Delta fstar Ract phi phiP psi Pcur Phat b)).
  set (SG := step03_global N M ii Pcur Pnext Phat).
  rewrite (Rplus_assoc SA SF SG).
  rewrite (Rplus_assoc SA SG SF).
  rewrite (Rplus_comm SF SG).
  reflexivity.
Qed.
