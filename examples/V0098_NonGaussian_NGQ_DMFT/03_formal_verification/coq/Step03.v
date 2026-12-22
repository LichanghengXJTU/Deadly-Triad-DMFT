From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step03_dot_sub_l :
  forall (D : nat) (u1 u2 v : Vec),
    dot D (fun j => u1 j - u2 j) v = dot D u1 v - dot D u2 v.
Proof.
  intros D u1 u2 v.
  unfold dot.
  rewrite <- sumN_minus.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step03_dot_scale_l :
  forall (D : nat) (c : R) (u v : Vec),
    dot D (fun j => c * u j) v = c * dot D u v.
Proof.
  intros D c u v.
  unfold dot.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Definition step03_Jphi
  (etaw : R) (Bn : nat) (F_b rho_b Del_b Delhat_b : R)
  (w wHat : Vec) : Vec :=
  fun j => Delhat_b * w j
           - ((etaw / INR Bn) * F_b * rho_b * Del_b) * wHat j.

Definition step03_Jphip
  (gamma Delhat_b : R) (w : Vec) : Vec :=
  fun j => (- (gamma * Delhat_b)) * w j.

Definition step03_Jpsi
  (etapi : R) (Bn : nat) (rho_b Del_b ract_b sigpi2 tauhat_b : R)
  (thpi thmu thpiHat : Vec) : Vec :=
  fun j =>
    tauhat_b * (thpi j - thmu j)
    - ((etapi / INR Bn) * rho_b * Del_b * ract_b / sigpi2) * thpiHat j.

Definition step03_lhs_batch
  (D Ndim Mdim Bn : nat) (gamma b_mu etaw etapi sigpi2 : R)
  (w thmu thpi wHat thpiHat : Vec)
  (phi phip psi : nat -> Vec)
  (F Fnext i_s rho Del ract tau Fhat Delhat tauhat : nat -> R)
  (b : nat) : R :=
  Fhat b * (Fnext b - i_s b - gamma * rho b * F b)
  + Delhat b *
      (Del b - ract b
       - gamma * dot D w (phip b) * / sqrt (INR Ndim)
       + dot D w (phi b) * / sqrt (INR Ndim))
  + tauhat b *
      (tau b - b_mu
       - dot D (fun j => thmu j - thpi j) (psi b) * / sqrt (INR Mdim))
  - ((etaw / INR Bn) * F b * rho b * Del b)
      * dot D wHat (phi b) * / sqrt (INR Ndim)
  - ((etapi / INR Bn) * rho b * Del b * ract b / sigpi2)
      * dot D thpiHat (psi b) * / sqrt (INR Mdim).

Definition step03_skin_batch
  (gamma b_mu : R)
  (F Fnext i_s rho Del ract tau Fhat Delhat tauhat : nat -> R)
  (b : nat) : R :=
  Fhat b * (Fnext b - i_s b - gamma * rho b * F b)
  + Delhat b * (Del b - ract b)
  + tauhat b * (tau b - b_mu).

Definition step03_feat_batch
  (D Ndim Mdim Bn : nat) (gamma etaw etapi sigpi2 : R)
  (w thpi thmu wHat thpiHat : Vec)
  (phi phip psi : nat -> Vec)
  (F rho Del ract Delhat tauhat : nat -> R)
  (b : nat) : R :=
  dot D (step03_Jphi etaw Bn (F b) (rho b) (Del b) (Delhat b) w wHat)
        (phi b) * / sqrt (INR Ndim)
  + dot D (step03_Jphip gamma (Delhat b) w)
          (phip b) * / sqrt (INR Ndim)
  + dot D
      (step03_Jpsi etapi Bn (rho b) (Del b) (ract b) sigpi2 (tauhat b)
                   thpi thmu thpiHat)
      (psi b) * / sqrt (INR Mdim).

Definition step03_S_fourier
  (D Ndim Mdim Bn : nat) (gamma b_mu etaw etapi sigpi2 : R)
  (X Xnext Xhat : Param3) (phi phip psi : nat -> Vec)
  (F Fnext i_s rho Del ract tau Fhat Delhat tauhat : nat -> R) : R :=
  sumN Bn (fun b =>
    step03_lhs_batch D Ndim Mdim Bn gamma b_mu etaw etapi sigpi2
      (p_w X) (p_mu X) (p_pi X) (p_w Xhat) (p_pi Xhat)
      phi phip psi F Fnext i_s rho Del ract tau Fhat Delhat tauhat b)
  + dot D (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  + dot D (p_pi Xhat) (fun j => p_pi Xnext j - p_pi X j)
  + dot D (p_mu Xhat) (fun j => p_mu Xnext j - p_mu X j).

Definition step03_S_kin
  (D Ndim Mdim Bn : nat) (gamma b_mu etaw etapi sigpi2 : R)
  (X Xnext Xhat : Param3) (phi phip psi : nat -> Vec)
  (F Fnext i_s rho Del ract tau Fhat Delhat tauhat : nat -> R) : R :=
  sumN Bn (fun b =>
    step03_skin_batch gamma b_mu
      F Fnext i_s rho Del ract tau Fhat Delhat tauhat b)
  + dot D (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  + dot D (p_pi Xhat) (fun j => p_pi Xnext j - p_pi X j)
  + dot D (p_mu Xhat) (fun j => p_mu Xnext j - p_mu X j).

Definition step03_S_feat
  (D Ndim Mdim Bn : nat) (gamma b_mu etaw etapi sigpi2 : R)
  (X Xnext Xhat : Param3) (phi phip psi : nat -> Vec)
  (F Fnext i_s rho Del ract tau Fhat Delhat tauhat : nat -> R) : R :=
  sumN Bn (fun b =>
    step03_feat_batch D Ndim Mdim Bn gamma etaw etapi sigpi2
      (p_w X) (p_pi X) (p_mu X) (p_w Xhat) (p_pi Xhat)
      phi phip psi F rho Del ract Delhat tauhat b).

Theorem v0098_ngq_step03_fourier_trace_split :
  forall (D Ndim Mdim Bn : nat)
         (gamma b_mu etaw etapi sigpi2 : R)
         (X Xnext Xhat : Param3)
         (phi phip psi : nat -> Vec)
         (F Fnext i_s rho Del ract tau Fhat Delhat tauhat : nat -> R),
    0 < INR Ndim ->
    0 < INR Mdim ->
    0 < INR Bn ->
    0 < sigpi2 ->
    step03_S_fourier D Ndim Mdim Bn gamma b_mu etaw etapi sigpi2
      X Xnext Xhat phi phip psi F Fnext i_s rho Del ract tau
      Fhat Delhat tauhat =
    step03_S_kin D Ndim Mdim Bn gamma b_mu etaw etapi sigpi2
      X Xnext Xhat phi phip psi F Fnext i_s rho Del ract tau
      Fhat Delhat tauhat
    + step03_S_feat D Ndim Mdim Bn gamma b_mu etaw etapi sigpi2
      X Xnext Xhat phi phip psi F Fnext i_s rho Del ract tau
      Fhat Delhat tauhat.
Proof.
  intros D Ndim Mdim Bn gamma b_mu etaw etapi sigpi2
         X Xnext Xhat phi phip psi
         F Fnext i_s rho Del ract tau Fhat Delhat tauhat
         HN HM HB HSig.
  assert (Hbatch : forall b : nat,
    step03_lhs_batch D Ndim Mdim Bn gamma b_mu etaw etapi sigpi2
      (p_w X) (p_mu X) (p_pi X) (p_w Xhat) (p_pi Xhat)
      phi phip psi F Fnext i_s rho Del ract tau Fhat Delhat tauhat b =
    step03_skin_batch gamma b_mu
      F Fnext i_s rho Del ract tau Fhat Delhat tauhat b
    + step03_feat_batch D Ndim Mdim Bn gamma etaw etapi sigpi2
      (p_w X) (p_pi X) (p_mu X) (p_w Xhat) (p_pi Xhat)
      phi phip psi F rho Del ract Delhat tauhat b).
  {
    intro b.
    unfold step03_lhs_batch, step03_skin_batch, step03_feat_batch,
           step03_Jphi, step03_Jphip, step03_Jpsi.
    rewrite (step03_dot_sub_l D
      (fun j : nat => Delhat b * p_w X j)
      (fun j : nat =>
         ((etaw / INR Bn) * F b * rho b * Del b) * p_w Xhat j)
      (phi b)).
    rewrite (step03_dot_sub_l D
      (fun j : nat => tauhat b * (p_pi X j - p_mu X j))
      (fun j : nat =>
         (((etapi / INR Bn) * rho b * Del b * ract b) / sigpi2)
           * p_pi Xhat j)
      (psi b)).
    rewrite !step03_dot_scale_l.
    rewrite (step03_dot_sub_l D (p_pi X) (p_mu X) (psi b)).
    rewrite (step03_dot_sub_l D (p_mu X) (p_pi X) (psi b)).
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  }
  unfold step03_S_fourier, step03_S_kin, step03_S_feat.
  assert (Hsum :
    sumN Bn (fun b =>
      step03_lhs_batch D Ndim Mdim Bn gamma b_mu etaw etapi sigpi2
        (p_w X) (p_mu X) (p_pi X) (p_w Xhat) (p_pi Xhat)
        phi phip psi F Fnext i_s rho Del ract tau Fhat Delhat tauhat b) =
    sumN Bn (fun b =>
      step03_skin_batch gamma b_mu
        F Fnext i_s rho Del ract tau Fhat Delhat tauhat b)
    + sumN Bn (fun b =>
      step03_feat_batch D Ndim Mdim Bn gamma etaw etapi sigpi2
        (p_w X) (p_pi X) (p_mu X) (p_w Xhat) (p_pi Xhat)
        phi phip psi F rho Del ract Delhat tauhat b)).
  {
    rewrite <- sumN_plus.
    apply sumN_ext.
    intros b Hb.
    exact (Hbatch b).
  }
  rewrite Hsum.
  lra.
Qed.
