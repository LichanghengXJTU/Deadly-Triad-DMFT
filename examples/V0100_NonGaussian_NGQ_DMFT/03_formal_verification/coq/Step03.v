From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step03_Jphi (B sN etaw Fcur rho Delta Dhat : R) (X Xhat : Param3) : Vec :=
  fun j =>
    (- (etaw / (B * sN))) * Fcur * rho * Delta * p_w Xhat j
    + (Dhat / sN) * p_w X j.

Definition step03_Jphip (gamma Dhat sN : R) (X : Param3) : Vec :=
  fun j => (- (gamma * Dhat / sN)) * p_w X j.

Definition step03_Jpsi (B sM etapi fstar rho Delta Ract sig2 tauhat : R) (X Xhat : Param3) : Vec :=
  fun j =>
    (- (etapi / (B * sM))) * fstar * rho * Delta * Ract / sig2 * p_pi Xhat j
    + (tauhat / sM) * (p_pi X j - p_mu X j).

Definition step03_LHS (N M : nat)
  (B sN sM sig2 etaw etapi gamma rho Fcur Fnxt Delta Ract fstar tau i reward bmu Fhat Dhat tauhat : R)
  (X Xnext Xhat : Param3) (phi_v phip_v psi_v : Vec) : R :=
  dot N (p_w Xhat)
    (fun j => p_w Xnext j - p_w X j
      - (etaw / (B * sN)) * Fcur * rho * Delta * phi_v j)
  + dot M (p_pi Xhat)
    (fun j => p_pi Xnext j - p_pi X j
      - (etapi / (B * sM)) * fstar * rho * Delta * Ract / sig2 * psi_v j)
  + dot M (p_mu Xhat) (fun j => p_mu Xnext j - p_mu X j)
  + Fhat * (Fnxt - i - gamma * rho * Fcur)
  + Dhat * (Delta - reward
      + (1 / sN) * dot N (p_w X) phi_v
      - (gamma / sN) * dot N (p_w X) phip_v)
  + tauhat * (tau - bmu
      + (1 / sM) * dot M (fun j => p_pi X j - p_mu X j) psi_v).

Definition step03_kin (N M : nat)
  (gamma rho Fcur Fnxt i Delta reward tau bmu Fhat Dhat tauhat : R)
  (X Xnext Xhat : Param3) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  + dot M (p_pi Xhat) (fun j => p_pi Xnext j - p_pi X j)
  + dot M (p_mu Xhat) (fun j => p_mu Xnext j - p_mu X j)
  + Fhat * (Fnxt - i - gamma * rho * Fcur)
  + Dhat * (Delta - reward)
  + tauhat * (tau - bmu).

Definition step03_feat (N M : nat)
  (B sN sM sig2 etaw etapi gamma rho Fcur Delta Ract fstar Dhat tauhat : R)
  (X Xhat : Param3) (phi_v phip_v psi_v : Vec) : R :=
  dot N (step03_Jphi B sN etaw Fcur rho Delta Dhat X Xhat) phi_v
  + dot N (step03_Jphip gamma Dhat sN X) phip_v
  + dot M (step03_Jpsi B sM etapi fstar rho Delta Ract sig2 tauhat X Xhat) psi_v.

Lemma step03_dot_add_l :
  forall (n : nat) (f g h : Vec),
    dot n (fun j => f j + g j) h = dot n f h + dot n g h.
Proof.
  intros n f g h.
  unfold dot.
  apply eq_trans with (y := sumN n (fun j => f j * h j + g j * h j)).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_plus; reflexivity.
Qed.

Lemma step03_dot_sub_l :
  forall (n : nat) (f g h : Vec),
    dot n (fun j => f j - g j) h = dot n f h - dot n g h.
Proof.
  intros n f g h.
  unfold dot.
  apply eq_trans with (y := sumN n (fun j => f j * h j - g j * h j)).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_minus; reflexivity.
Qed.

Lemma step03_dot_scale_l :
  forall (n : nat) (c : R) (f g : Vec),
    dot n (fun j => c * f j) g = c * dot n f g.
Proof.
  intros n c f g.
  unfold dot.
  apply eq_trans with (y := sumN n (fun j => c * (f j * g j))).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_scale_l; reflexivity.
Qed.

Lemma step03_dot_add_r :
  forall (n : nat) (f g h : Vec),
    dot n f (fun j => g j + h j) = dot n f g + dot n f h.
Proof.
  intros n f g h.
  unfold dot.
  apply eq_trans with (y := sumN n (fun j => f j * g j + f j * h j)).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_plus; reflexivity.
Qed.

Lemma step03_dot_sub_r :
  forall (n : nat) (f g h : Vec),
    dot n f (fun j => g j - h j) = dot n f g - dot n f h.
Proof.
  intros n f g h.
  unfold dot.
  apply eq_trans with (y := sumN n (fun j => f j * g j - f j * h j)).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_minus; reflexivity.
Qed.

Lemma step03_dot_scale_r :
  forall (n : nat) (c : R) (f g : Vec),
    dot n f (fun j => c * g j) = c * dot n f g.
Proof.
  intros n c f g.
  unfold dot.
  apply eq_trans with (y := sumN n (fun j => c * (f j * g j))).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_scale_l; reflexivity.
Qed.

Lemma step03_dot_lin_l :
  forall (n : nat) (c d : R) (f g h : Vec),
    dot n (fun j => c * f j + d * g j) h =
      c * dot n f h + d * dot n g h.
Proof.
  intros n c d f g h.
  rewrite step03_dot_add_l.
  rewrite step03_dot_scale_l.
  rewrite step03_dot_scale_l.
  reflexivity.
Qed.

Theorem v0100_ngq_step03_fourier_trace_split :
  forall (N M : nat)
    (B sN sM sig2 etaw etapi gamma rho Fcur Fnxt Delta Ract fstar tau i reward bmu Fhat Dhat tauhat : R)
    (X Xnext Xhat : Param3)
    (phi_v phip_v psi_v : Vec),
    0 < B ->
    0 < sN ->
    0 < sM ->
    0 < sig2 ->
    step03_LHS N M B sN sM sig2 etaw etapi gamma rho Fcur Fnxt Delta Ract fstar tau i reward bmu Fhat Dhat tauhat X Xnext Xhat phi_v phip_v psi_v =
    step03_kin N M gamma rho Fcur Fnxt i Delta reward tau bmu Fhat Dhat tauhat X Xnext Xhat +
    step03_feat N M B sN sM sig2 etaw etapi gamma rho Fcur Delta Ract fstar Dhat tauhat X Xhat phi_v phip_v psi_v.
Proof.
  intros N M B sN sM sig2 etaw etapi gamma rho Fcur Fnxt Delta Ract fstar tau i reward bmu Fhat Dhat tauhat X Xnext Xhat phi_v phip_v psi_v HB HsN HsM Hsig2.
  unfold step03_LHS, step03_kin, step03_feat.
  unfold step03_Jphi, step03_Jphip, step03_Jpsi.

  rewrite (step03_dot_sub_r N (p_w Xhat)
    (fun j => p_w Xnext j - p_w X j)
    (fun j => (etaw / (B * sN)) * Fcur * rho * Delta * phi_v j)).
  rewrite (step03_dot_scale_r N
    ((etaw / (B * sN)) * Fcur * rho * Delta)
    (p_w Xhat) phi_v).

  rewrite (step03_dot_sub_r M (p_pi Xhat)
    (fun j => p_pi Xnext j - p_pi X j)
    (fun j => (etapi / (B * sM)) * fstar * rho * Delta * Ract / sig2 * psi_v j)).
  rewrite (step03_dot_scale_r M
    ((etapi / (B * sM)) * fstar * rho * Delta * Ract / sig2)
    (p_pi Xhat) psi_v).

  rewrite (step03_dot_lin_l N
    ((- (etaw / (B * sN))) * Fcur * rho * Delta)
    (Dhat / sN)
    (p_w Xhat) (p_w X) phi_v).

  rewrite (step03_dot_scale_l N
    (- (gamma * Dhat / sN))
    (p_w X) phip_v).

  rewrite (step03_dot_lin_l M
    ((- (etapi / (B * sM))) * fstar * rho * Delta * Ract / sig2)
    (tauhat / sM)
    (p_pi Xhat)
    (fun j => p_pi X j - p_mu X j)
    psi_v).

  assert (HBnz : B <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HsNnz : sN <> 0) by (apply Rgt_not_eq; exact HsN).
  assert (HsMnz : sM <> 0) by (apply Rgt_not_eq; exact HsM).
  assert (Hsig2nz : sig2 <> 0) by (apply Rgt_not_eq; exact Hsig2).
  assert (HBsN : B * sN <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsN]).
  assert (HBsM : B * sM <> 0) by
    (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsM]).

  field; repeat split; assumption.
Qed.
