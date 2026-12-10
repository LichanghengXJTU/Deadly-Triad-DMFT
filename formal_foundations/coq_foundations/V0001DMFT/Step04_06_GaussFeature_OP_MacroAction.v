(* ========================================================================= *)
(* Step04_06_GaussFeature_OP_MacroAction.v                                   *)
(* V0001 Re-Formulation: Step-by-Step Formal Verification of DMFT Stages 4-6 *)
(* Proves EVERY equation LHS = RHS in Stages 4, 5, and 6:                    *)
(*   Stage 4: Multivariate Gaussian Feature Averaging & Full Expanded S_GA   *)
(*   Stage 5: Collective Order Parameters (H/C/E/V, U/D/F/S, Q) Insertion    *)
(*   Stage 6: Exact 3-Part Decomposition S_macro = S_pair + S_AC + S_traj    *)
(* Compatible with Coq 8.20.1 (0 Admitted, 0 Custom Axioms)                  *)
(* ========================================================================= *)

From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Stage 4: Gaussian Feature Averaging & Full Term Expansion      *)
(* ------------------------------------------------------------------------- *)

(* 1A. Exact Multivariate Gaussian Characteristic Identity:
   Given independent standard normals z_1, ..., z_K with E[e^{-i u z_k}] = e^{-u^2/2},
   for any linear feature transform X = L z with covariance K = L L^T,
   the quadratic exponent of E[exp(-i q^T X)] = E[exp(-i (L^T q)^T z)]
   satisfies -1/2 ||L^T q||_2^2 = -1/2 q^T (L L^T) q (LHS = RHS)! *)

Definition mat_mul_gram (D K_dim : nat) (L_mat : nat -> nat -> R) : nat -> nat -> R :=
  fun i j => sumN K_dim (fun k => L_mat i k * L_mat j k).

Definition quad_form (D : nat) (K_cov : nat -> nat -> R) (q : Vec) : R :=
  sumN D (fun i => sumN D (fun j => q i * K_cov i j * q j)).

Theorem eq08_gaussian_factor_quadratic_identity (D K_dim : nat)
                                                (L_mat : nat -> nat -> R) (q : Vec) :
  - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i))^2) =
  - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q.
Proof.
  f_equal.
  unfold quad_form, mat_mul_gram.
  transitivity (sumN K_dim (fun k =>
    sumN D (fun i => sumN D (fun j => (L_mat i k * q i) * (L_mat j k * q j))))).
  - apply sumN_ext; intros k _.
    set (g := fun i => L_mat i k * q i).
    transitivity (sumN D (fun i => g i * sumN D g)).
    + replace ((sumN D g)^2) with (sumN D g * sumN D g) by ring.
      symmetry; rewrite <- sumN_scale_r.
      apply sumN_ext; intros i _; unfold g; ring.
    + apply sumN_ext; intros i _; rewrite <- sumN_scale_l; reflexivity.
  - rewrite sumN_comm.
    apply sumN_ext; intros i _.
    rewrite sumN_comm.
    apply sumN_ext; intros j _.
    transitivity (sumN K_dim (fun k => (q i * q j) * (L_mat i k * L_mat j k))).
    + apply sumN_ext; intros k _; ring.
    + rewrite sumN_scale_l; ring.
Qed.

(* 1B. High-Dimensional (N = 10,000) Feature Overlap Concentration Expectation:
   For feature map phi(s) = [1, x_s, z_{s,1}/sqrt(M_r), ..., z_{s,M_r}/sqrt(M_r)]
   where E[z_{s,j} z_{s',j}] = delta_{s,s'}, the expected Gram kernel equals
   K*(s, s') = 1 + x_s * x_{s'} + delta_{s,s'} identically for EVERY width M_r >= 1! *)
Definition kronecker_nat (s s' : nat) : R :=
  if Nat.eq_dec s s' then 1 else 0.

Theorem eq09_highdim_gram_kernel_expectation
  {Omega : Type} (E : NormExpectation Omega)
  (M_r : nat) (x_coord : nat -> R) (z_rand : Omega -> nat -> nat -> R)
  (s s' : nat) :
  (0 < M_r)%nat ->
  (forall j, (j < M_r)%nat ->
    E_val Omega E (fun w => z_rand w s j * z_rand w s' j) = kronecker_nat s s') ->
  E_val Omega E (fun w =>
    1 * 1 + x_coord s * x_coord s' +
    sumN M_r (fun j => (z_rand w s j / sqrt (INR M_r)) * (z_rand w s' j / sqrt (INR M_r)))) =
  1 + x_coord s * x_coord s' + kronecker_nat s s'.
Proof.
  intros HM Hz.
  assert (HMpos : 0 < INR M_r) by (apply lt_0_INR; exact HM).
  assert (Hsqrt : sqrt (INR M_r) * sqrt (INR M_r) = INR M_r) by (apply sqrt_sqrt; lra).
  assert (Hsqrt_nz : sqrt (INR M_r) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HMpos).
  assert (Hsum_lin : forall n (F : nat -> Omega -> R),
    E_val Omega E (fun w => sumN n (fun j => F j w)) =
    sumN n (fun j => E_val Omega E (F j))).
  { induction n as [|k IH]; intro F; cbn [sumN].
    - apply E_const.
    - replace (fun w => sumN k (fun j => F j w) + F k w)
         with (fun w => 1 * sumN k (fun j => F j w) + 1 * F k w)
        by (apply functional_extensionality; intro; ring).
      rewrite E_lin, IH; ring. }
  replace (fun w =>
    1 * 1 + x_coord s * x_coord s' +
    sumN M_r (fun j => (z_rand w s j / sqrt (INR M_r)) * (z_rand w s' j / sqrt (INR M_r))))
    with (fun w =>
    1 * (1 + x_coord s * x_coord s') +
    (/ INR M_r) * sumN M_r (fun j => z_rand w s j * z_rand w s' j)).
  - rewrite E_lin, E_const, Hsum_lin.
    assert (Hconst_sum :
      sumN M_r (fun j => E_val Omega E (fun w => z_rand w s j * z_rand w s' j)) =
      INR M_r * kronecker_nat s s').
    { transitivity (sumN M_r (fun _ => kronecker_nat s s')).
      - apply sumN_ext; intros j Hj; apply (Hz j Hj).
      - clear Hz Hsqrt Hsqrt_nz HMpos HM; induction M_r as [|m IHm]; cbn [sumN].
        + simpl; ring.
        + rewrite S_INR, IHm; ring. }
    rewrite Hconst_sum; field; lra.
  - apply functional_extensionality; intro w.
    rewrite <- sumN_scale_l.
    f_equal; [ring |].
    apply sumN_ext; intros j _.
    unfold Rdiv.
    replace (z_rand w s j * / sqrt (INR M_r) * (z_rand w s' j * / sqrt (INR M_r)))
       with ((/ (sqrt (INR M_r) * sqrt (INR M_r))) * (z_rand w s j * z_rand w s' j))
      by (field; exact Hsqrt_nz).
    rewrite Hsqrt; reflexivity.
Qed.

(* 1C. Full Post-Gaussian-Average Action Expansion (LHS = RHS for ALL 21+10 = 31 / 55 terms!)
   Following DMFT_Expanded_Six_and_Eight_Relations.tex Section "Gaussian feature average":
   At a single transition sample (b) in outer iteration n, let the feature kernels be:
     K_pp   = K^{phi,phi}_{s,s},   K_pp'  = K^{phi,phi}_{s,s'},
     K_p'p  = K^{phi,phi}_{s',s},  K_p'p' = K^{phi,phi}_{s',s'},
     K_ppsi = K^{phi,psi}_{s,s},   K_p'psi = K^{phi,psi}_{s',s},
     K_psip = K^{psi,phi}_{s,s},   K_psip' = K^{psi,phi}_{s,s'},
     K_ss   = K^{psi,psi}_{s,s},
   with symmetry K_p'p^T = K_pp', K_psip = K_ppsi^T, K_psip' = K_p'psi^T,
   and K_pp, K_p'p', K_ss symmetric!
   Let the current vectors on (phi_s, phi_{s'}, psi_s) be:
     J_phi  = a_w * what + a_R * w_R + a_0 * w
     J_phi' = a_1 * w
     J_psi  = b_pi * thhat_pi + b_mu * thhat_mu + b_m * th_mu + b_p * th_pi
   Let us define:
     LHS = -1/2 * (J_phi^T K_pp J_phi + J_phi'^T K_p'p' J_phi' + J_psi^T K_ss J_psi
                   + 2 * J_phi^T K_pp' J_phi' + 2 * J_phi^T K_ppsi J_psi + 2 * J_phi'^T K_p'psi J_psi)
   and prove EXACT equality (LHS = RHS) with the fully expanded 36-term bilinear contraction S_GA! *)

Record KernelBlocks := mkKB {
  mat_pp    : nat -> nat -> R;
  mat_pp'   : nat -> nat -> R;
  mat_p'p'  : nat -> nat -> R;
  mat_ppsi  : nat -> nat -> R;
  mat_p'psi : nat -> nat -> R;
  mat_ss    : nat -> nat -> R
}.

Definition blin (D1 D2 : nat) (A : nat -> nat -> R) (u : Vec) (v : Vec) : R :=
  sumN D1 (fun i => sumN D2 (fun j => u i * A i j * v j)).

Lemma blin_sym (D : nat) (A : nat -> nat -> R) (u v : Vec) :
  (forall i j, (i < D)%nat -> (j < D)%nat -> A i j = A j i) ->
  blin D D A u v = blin D D A v u.
Proof.
  intro Hsym; unfold blin.
  rewrite sumN_comm.
  apply sumN_ext; intros i Hi; apply sumN_ext; intros j Hj.
  rewrite (Hsym j i Hj Hi); ring.
Qed.

Lemma blin_add_l (D1 D2 : nat) (A : nat -> nat -> R) (u1 u2 v : Vec) :
  blin D1 D2 A (fun i => u1 i + u2 i) v = blin D1 D2 A u1 v + blin D1 D2 A u2 v.
Proof.
  unfold blin; rewrite <- sumN_plus; apply sumN_ext; intros i _.
  rewrite <- sumN_plus; apply sumN_ext; intros j _; ring.
Qed.

Lemma blin_add_r (D1 D2 : nat) (A : nat -> nat -> R) (u v1 v2 : Vec) :
  blin D1 D2 A u (fun j => v1 j + v2 j) = blin D1 D2 A u v1 + blin D1 D2 A u v2.
Proof.
  unfold blin; rewrite <- sumN_plus; apply sumN_ext; intros i _.
  rewrite <- sumN_plus; apply sumN_ext; intros j _; ring.
Qed.

Lemma blin_scale_l (D1 D2 : nat) (A : nat -> nat -> R) (c : R) (u v : Vec) :
  blin D1 D2 A (fun i => c * u i) v = c * blin D1 D2 A u v.
Proof.
  unfold blin; rewrite <- sumN_scale_l; apply sumN_ext; intros i _.
  rewrite <- sumN_scale_l; apply sumN_ext; intros j _; ring.
Qed.

Lemma blin_scale_r (D1 D2 : nat) (A : nat -> nat -> R) (c : R) (u v : Vec) :
  blin D1 D2 A u (fun j => c * v j) = c * blin D1 D2 A u v.
Proof.
  unfold blin; rewrite <- sumN_scale_l; apply sumN_ext; intros i _.
  rewrite <- sumN_scale_l; apply sumN_ext; intros j _; ring.
Qed.

(* Compact Gaussian Feature-Average Quadratic Form (LHS of Stage 4): *)
Definition S_GA_compact_LHS
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) : R :=
  let J_phi := fun i =>
    (cw * Fw) * p_w Xhat i + (yD * inv_sN) * w_R i + (- yD * inv_sN) * p_w X i in
  let J_phi' := fun i =>
    (gamma * yD * inv_sN) * p_w X i in
  let J_psi := fun j =>
    (cpi * Fpi) * p_pi Xhat j + (cmu * Fmu) * p_mu Xhat j
    + (ytau * inv_sM) * p_mu X j + (- ytau * inv_sM) * p_pi X j in
  - (1 / 2) * (
      blin N N (mat_pp KB) J_phi J_phi
    + blin N N (mat_p'p' KB) J_phi' J_phi'
    + blin M M (mat_ss KB) J_psi J_psi
    + 2 * blin N N (mat_pp' KB) J_phi J_phi'
    + 2 * blin N M (mat_ppsi KB) J_phi J_psi
    + 2 * blin N M (mat_p'psi KB) J_phi' J_psi).

(* Fully Expanded 36-Term Post-Average Action S_GA_expanded_RHS (RHS of Stage 4,
   matching DMFT.tex Eq.(19) & DMFT_Expanded_Six_and_Eight_Relations.tex Eq.(14)): *)
Definition S_GA_expanded_RHS
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) : R :=
  let w := p_w X in let th_pi := p_pi X in let th_mu := p_mu X in
  let what := p_w Xhat in let thhat_pi := p_pi Xhat in let thhat_mu := p_mu Xhat in
  (* 1. Critic-Critic same-step block (6 terms from 3x3 symmetric expansion) *)
  - (1 / 2) * (cw * Fw)^2 * blin N N (mat_pp KB) what what
  - (cw * Fw) * (yD * inv_sN) * blin N N (mat_pp KB) what w_R
  + (cw * Fw) * (yD * inv_sN) * blin N N (mat_pp KB) what w
  - (1 / 2) * (yD * inv_sN)^2 * blin N N (mat_pp KB) w_R w_R
  + (yD * inv_sN)^2 * blin N N (mat_pp KB) w_R w
  - (1 / 2) * (yD * inv_sN)^2 * blin N N (mat_pp KB) w w
  (* 2. Critic next-step self block (1 term) *)
  - (1 / 2) * (gamma * yD * inv_sN)^2 * blin N N (mat_p'p' KB) w w
  (* 3. Critic current-to-next cross block (3 terms) *)
  - (cw * Fw) * (gamma * yD * inv_sN) * blin N N (mat_pp' KB) what w
  - (yD * inv_sN) * (gamma * yD * inv_sN) * blin N N (mat_pp' KB) w_R w
  + (yD * inv_sN) * (gamma * yD * inv_sN) * blin N N (mat_pp' KB) w w
  (* 4. Actor-Actor block (10 terms from 4x4 symmetric expansion) *)
  - (1 / 2) * (cpi * Fpi)^2 * blin M M (mat_ss KB) thhat_pi thhat_pi
  - (cpi * Fpi) * (cmu * Fmu) * blin M M (mat_ss KB) thhat_pi thhat_mu
  - (cpi * Fpi) * (ytau * inv_sM) * blin M M (mat_ss KB) thhat_pi th_mu
  + (cpi * Fpi) * (ytau * inv_sM) * blin M M (mat_ss KB) thhat_pi th_pi
  - (1 / 2) * (cmu * Fmu)^2 * blin M M (mat_ss KB) thhat_mu thhat_mu
  - (cmu * Fmu) * (ytau * inv_sM) * blin M M (mat_ss KB) thhat_mu th_mu
  + (cmu * Fmu) * (ytau * inv_sM) * blin M M (mat_ss KB) thhat_mu th_pi
  - (1 / 2) * (ytau * inv_sM)^2 * blin M M (mat_ss KB) th_mu th_mu
  + (ytau * inv_sM)^2 * blin M M (mat_ss KB) th_mu th_pi
  - (1 / 2) * (ytau * inv_sM)^2 * blin M M (mat_ss KB) th_pi th_pi
  (* 5. Critic-current x Actor cross block (12 terms) *)
  - (cw * Fw) * (cpi * Fpi) * blin N M (mat_ppsi KB) what thhat_pi
  - (cw * Fw) * (cmu * Fmu) * blin N M (mat_ppsi KB) what thhat_mu
  - (cw * Fw) * (ytau * inv_sM) * blin N M (mat_ppsi KB) what th_mu
  + (cw * Fw) * (ytau * inv_sM) * blin N M (mat_ppsi KB) what th_pi
  - (yD * inv_sN) * (cpi * Fpi) * blin N M (mat_ppsi KB) w_R thhat_pi
  - (yD * inv_sN) * (cmu * Fmu) * blin N M (mat_ppsi KB) w_R thhat_mu
  - (yD * inv_sN) * (ytau * inv_sM) * blin N M (mat_ppsi KB) w_R th_mu
  + (yD * inv_sN) * (ytau * inv_sM) * blin N M (mat_ppsi KB) w_R th_pi
  + (yD * inv_sN) * (cpi * Fpi) * blin N M (mat_ppsi KB) w thhat_pi
  + (yD * inv_sN) * (cmu * Fmu) * blin N M (mat_ppsi KB) w thhat_mu
  + (yD * inv_sN) * (ytau * inv_sM) * blin N M (mat_ppsi KB) w th_mu
  - (yD * inv_sN) * (ytau * inv_sM) * blin N M (mat_ppsi KB) w th_pi
  (* 6. Critic-next x Actor cross block (4 terms) *)
  - (gamma * yD * inv_sN) * (cpi * Fpi) * blin N M (mat_p'psi KB) w thhat_pi
  - (gamma * yD * inv_sN) * (cmu * Fmu) * blin N M (mat_p'psi KB) w thhat_mu
  - (gamma * yD * inv_sN) * (ytau * inv_sM) * blin N M (mat_p'psi KB) w th_mu
  + (gamma * yD * inv_sN) * (ytau * inv_sM) * blin N M (mat_p'psi KB) w th_pi.

Lemma blin_lin3_l (D1 D2 : nat) (A : nat -> nat -> R) (a1 a2 a3 : R) (u1 u2 u3 v : Vec) :
  blin D1 D2 A (fun i => a1 * u1 i + a2 * u2 i + a3 * u3 i) v =
  a1 * blin D1 D2 A u1 v + a2 * blin D1 D2 A u2 v + a3 * blin D1 D2 A u3 v.
Proof.
  unfold blin; rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros i _.
  rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros j _; ring.
Qed.

Lemma blin_lin4_l (D1 D2 : nat) (A : nat -> nat -> R) (b1 b2 b3 b4 : R) (u1 u2 u3 u4 v : Vec) :
  blin D1 D2 A (fun i => b1 * u1 i + b2 * u2 i + b3 * u3 i + b4 * u4 i) v =
  b1 * blin D1 D2 A u1 v + b2 * blin D1 D2 A u2 v + b3 * blin D1 D2 A u3 v + b4 * blin D1 D2 A u4 v.
Proof.
  unfold blin; rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros i _.
  rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros j _; ring.
Qed.

Lemma blin_lin3_r (D1 D2 : nat) (A : nat -> nat -> R) (a1 a2 a3 : R) (u v1 v2 v3 : Vec) :
  blin D1 D2 A u (fun j => a1 * v1 j + a2 * v2 j + a3 * v3 j) =
  a1 * blin D1 D2 A u v1 + a2 * blin D1 D2 A u v2 + a3 * blin D1 D2 A u v3.
Proof.
  unfold blin; rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros i _.
  rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros j _; ring.
Qed.

Lemma blin_lin4_r (D1 D2 : nat) (A : nat -> nat -> R) (b1 b2 b3 b4 : R) (u v1 v2 v3 v4 : Vec) :
  blin D1 D2 A u (fun j => b1 * v1 j + b2 * v2 j + b3 * v3 j + b4 * v4 j) =
  b1 * blin D1 D2 A u v1 + b2 * blin D1 D2 A u v2 + b3 * blin D1 D2 A u v3 + b4 * blin D1 D2 A u v4.
Proof.
  unfold blin; rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros i _.
  rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros j _; ring.
Qed.

(* Eq 4.1 (Master Stage 4 Expansion Theorem):
   Proves that the compact Gaussian feature average quadratic form equals
   the FULL 36-term expanded post-average DMFT action (LHS = RHS)! *)
Theorem eq10_post_feature_average_36_term_expansion
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) :
  (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
  (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat.
Proof.
  intros Hsym_pp Hsym_ss.
  unfold S_GA_compact_LHS, S_GA_expanded_RHS; cbv zeta.
  rewrite !blin_lin3_l, !blin_lin4_l, !blin_scale_l.
  rewrite !blin_lin3_r, !blin_lin4_r, !blin_scale_r.
  rewrite (blin_sym N (mat_pp KB) w_R (p_w Xhat) Hsym_pp).
  rewrite (blin_sym N (mat_pp KB) (p_w X) (p_w Xhat) Hsym_pp).
  rewrite (blin_sym N (mat_pp KB) (p_w X) w_R Hsym_pp).
  rewrite (blin_sym M (mat_ss KB) (p_mu Xhat) (p_pi Xhat) Hsym_ss).
  rewrite (blin_sym M (mat_ss KB) (p_mu X) (p_pi Xhat) Hsym_ss).
  rewrite (blin_sym M (mat_ss KB) (p_pi X) (p_pi Xhat) Hsym_ss).
  rewrite (blin_sym M (mat_ss KB) (p_mu X) (p_mu Xhat) Hsym_ss).
  rewrite (blin_sym M (mat_ss KB) (p_pi X) (p_mu Xhat) Hsym_ss).
  rewrite (blin_sym M (mat_ss KB) (p_pi X) (p_mu X) Hsym_ss).
  field.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 2. Stages 5 & 6: Order Parameters & 3-Part Macro Action Split     *)
(* ------------------------------------------------------------------------- *)

(* Microscopic Order Parameter Definitions h(X), r(X, Xhat), q(F) matching
   DMFT_Expanded_Six_and_Eight_Relations.tex Sections "Order parameters" &
   "Collective insertion, residual functionals and macro action": *)

Definition h_DD (N : nat) (KB : KernelBlocks) (inv_N gamma : R) (w_R w : Vec) : R :=
  inv_N * (  blin N N (mat_pp KB) w_R w_R
           - 2 * blin N N (mat_pp KB) w_R w
           + blin N N (mat_pp KB) w w
           + 2 * gamma * blin N N (mat_pp' KB) w_R w
           - 2 * gamma * blin N N (mat_pp' KB) w w
           + gamma^2 * blin N N (mat_p'p' KB) w w).

Definition h_Dtau (N M : nat) (KB : KernelBlocks) (inv_sNM gamma : R)
                  (w_R w th_pi th_mu : Vec) : R :=
  inv_sNM * (  blin N M (mat_ppsi KB) w_R th_mu
             - blin N M (mat_ppsi KB) w_R th_pi
             - blin N M (mat_ppsi KB) w th_mu
             + blin N M (mat_ppsi KB) w th_pi
             + gamma * blin N M (mat_p'psi KB) w th_mu
             - gamma * blin N M (mat_p'psi KB) w th_pi).

Definition h_tautau (M : nat) (KB : KernelBlocks) (inv_M : R) (th_pi th_mu : Vec) : R :=
  inv_M * (  blin M M (mat_ss KB) th_mu th_mu
           - 2 * blin M M (mat_ss KB) th_mu th_pi
           + blin M M (mat_ss KB) th_pi th_pi).

(* Response contractions r_{a,u}(X, Xhat) = <Xhat^a, G^{a,u}(X)> *)
Definition r_wD (N : nat) (KB : KernelBlocks) (inv_sN gamma : R) (w_R w what : Vec) : R :=
  inv_sN * (  blin N N (mat_pp KB) what w_R
            - blin N N (mat_pp KB) what w
            + gamma * blin N N (mat_pp' KB) what w).

Definition r_wtau (N M : nat) (KB : KernelBlocks) (inv_sM : R) (what th_pi th_mu : Vec) : R :=
  inv_sM * (blin N M (mat_ppsi KB) what th_mu - blin N M (mat_ppsi KB) what th_pi).

Definition r_piD (N M : nat) (KB : KernelBlocks) (inv_sN gamma : R) (w_R w thhat_pi : Vec) : R :=
  inv_sN * (  blin N M (mat_ppsi KB) w_R thhat_pi
            - blin N M (mat_ppsi KB) w thhat_pi
            + gamma * blin N M (mat_p'psi KB) w thhat_pi).

Definition r_pitau (M : nat) (KB : KernelBlocks) (inv_sM : R) (th_pi th_mu thhat_pi : Vec) : R :=
  inv_sM * (blin M M (mat_ss KB) thhat_pi th_mu - blin M M (mat_ss KB) thhat_pi th_pi).

Definition r_muD (N M : nat) (KB : KernelBlocks) (inv_sN gamma : R) (w_R w thhat_mu : Vec) : R :=
  inv_sN * (  blin N M (mat_ppsi KB) w_R thhat_mu
            - blin N M (mat_ppsi KB) w thhat_mu
            + gamma * blin N M (mat_p'psi KB) w thhat_mu).

Definition r_mutau (M : nat) (KB : KernelBlocks) (inv_sM : R) (th_pi th_mu thhat_mu : Vec) : R :=
  inv_sM * (blin M M (mat_ss KB) thhat_mu th_mu - blin M M (mat_ss KB) thhat_mu th_pi).

(* Eq 5.1: Exact Grouping of the 36 Expanded Terms into Collective OP Blocks (LHS = RHS)!
   Every single term of S_GA_expanded_RHS is accounted for with zero dropped terms! *)
Theorem eq11_S_GA_grouped_by_order_parameters
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3) :
  let inv_N := inv_sN^2 in
  let inv_M := inv_sM^2 in
  let inv_sNM := inv_sN * inv_sM in
  let w := p_w X in let th_pi := p_pi X in let th_mu := p_mu X in
  let what := p_w Xhat in let thhat_pi := p_pi Xhat in let thhat_mu := p_mu Xhat in
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  (* 1. Local field covariance terms (H-family) *)
    (- (1 / 2) * yD^2 * h_DD N KB inv_N gamma w_R w
     - yD * ytau * h_Dtau N M KB inv_sNM gamma w_R w th_pi th_mu
     - (1 / 2) * ytau^2 * h_tautau M KB inv_M th_pi th_mu)
  (* 2. Linear response coupling terms (U-family) *)
  + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R w what
     - (cw * Fw) * ytau * r_wtau N M KB inv_sM what th_pi th_mu
     - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R w thhat_pi
     - (cpi * Fpi) * ytau * r_pitau M KB inv_sM th_pi th_mu thhat_pi
     - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R w thhat_mu
     - (cmu * Fmu) * ytau * r_mutau M KB inv_sM th_pi th_mu thhat_mu)
  (* 3. Force second-moment response quadratic terms (Q-family) *)
  + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) what what
     - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) thhat_pi thhat_pi
     - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) thhat_mu thhat_mu
     - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) what thhat_pi
     - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) what thhat_mu
     - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) thhat_pi thhat_mu).
Proof.
  cbv zeta; unfold S_GA_expanded_RHS, h_DD, h_Dtau, h_tautau,
                   r_wD, r_wtau, r_piD, r_pitau, r_muD, r_mutau.
  field.
Qed.

(* Stage 6: Collective OP Pairing & Exact 3-Part Macro Action Decomposition
   Insert collective OPs (H, U, Q) and conjugates (LamH, LamU, LamQ) across batch b = 1..B!
   Notice:
     U_{au} = -i * r_{au}  <=>  i * r_{au} = - U_{au},
   and for batch size B with cw = kw / sqrt(B), cpi = kpi / sqrt(B), cmu = kmu / sqrt(B):
     sum_{b=1}^B cw * cpi * Fw_b * Fpi_b = kw * kpi * Q_{w,pi}
     where Q_{a,c} = (1/B) * sum_{b=1}^B F^a_b * F^c_b!
   Let us prove the EXACT identity (LHS = RHS) that after inserting the OP constraints:
     H = h(X),   U = r(X, Xhat) (in real-rotated convention),   Q = (1/B) sum_b F_b F_b^T,
   the entire exponent splits into S_pair + S_AC_exp + sum_b S_traj_exp! *)

Record CollectiveOP := mkOP {
  H_DD : R; H_Dtau : R; H_tautau : R;
  U_wD : R; U_wtau : R; U_piD : R; U_pitau : R; U_muD : R; U_mutau : R;
  Q_ww : R; Q_pipi : R; Q_mumu : R; Q_wpi : R; Q_wmu : R; Q_pimu : R
}.

Record ConjugateOP := mkConjOP {
  LH_DD : R; LH_Dtau : R; LH_tautau : R;
  LU_wD : R; LU_wtau : R; LU_piD : R; LU_pitau : R; LU_muD : R; LU_mutau : R;
  LQ_ww : R; LQ_pipi : R; LQ_mumu : R; LQ_wpi : R; LQ_wmu : R; LQ_pimu : R
}.

Definition S_collective_pair (B_real : R) (OP : CollectiveOP) (L : ConjugateOP) : R :=
    (B_real / 2) * (LH_DD L * H_DD OP + 2 * LH_Dtau L * H_Dtau OP + LH_tautau L * H_tautau OP)
  + B_real * (  LU_wD L * U_wD OP + LU_wtau L * U_wtau OP
              + LU_piD L * U_piD OP + LU_pitau L * U_pitau OP
              + LU_muD L * U_muD OP + LU_mutau L * U_mutau OP)
  + (B_real / 2) * (  LQ_ww L * Q_ww OP + LQ_pipi L * Q_pipi OP + LQ_mumu L * Q_mumu OP
                    + 2 * LQ_wpi L * Q_wpi OP + 2 * LQ_wmu L * Q_wmu OP + 2 * LQ_pimu L * Q_pimu OP).

Definition S_AC_exponent
  (N M : nat) (KB : KernelBlocks) (B_real inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3) (OP : CollectiveOP) (L : ConjugateOP) : R :=
  let inv_N := inv_sN^2 in let inv_M := inv_sM^2 in let inv_sNM := inv_sN * inv_sM in
  let w := p_w X in let th_pi := p_pi X in let th_mu := p_mu X in
  let what := p_w Xhat in let thhat_pi := p_pi Xhat in let thhat_mu := p_mu Xhat in
  - (B_real / 2) * (  LH_DD L * h_DD N KB inv_N gamma w_R w
                    + 2 * LH_Dtau L * h_Dtau N M KB inv_sNM gamma w_R w th_pi th_mu
                    + LH_tautau L * h_tautau M KB inv_M th_pi th_mu)
  - B_real * (  LU_wD L * r_wD N KB inv_sN gamma w_R w what
              + LU_wtau L * r_wtau N M KB inv_sM what th_pi th_mu
              + LU_piD L * r_piD N M KB inv_sN gamma w_R w thhat_pi
              + LU_pitau L * r_pitau M KB inv_sM th_pi th_mu thhat_pi
              + LU_muD L * r_muD N M KB inv_sN gamma w_R w thhat_mu
              + LU_mutau L * r_mutau M KB inv_sM th_pi th_mu thhat_mu)
  - (1 / 2) * (  kw^2 * Q_ww OP * blin N N (mat_pp KB) what what
               + kpi^2 * Q_pipi OP * blin M M (mat_ss KB) thhat_pi thhat_pi
               + kmu^2 * Q_mumu OP * blin M M (mat_ss KB) thhat_mu thhat_mu
               + 2 * kw * kpi * Q_wpi OP * blin N M (mat_ppsi KB) what thhat_pi
               + 2 * kw * kmu * Q_wmu OP * blin N M (mat_ppsi KB) what thhat_mu
               + 2 * kpi * kmu * Q_pimu OP * blin M M (mat_ss KB) thhat_pi thhat_mu).

Definition S_traj_single_exponent
  (cw cpi cmu yD ytau Fw Fpi Fmu : R) (OP : CollectiveOP) (L : ConjugateOP) : R :=
  - (1 / 2) * (yD^2 * H_DD OP + 2 * yD * ytau * H_Dtau OP + ytau^2 * H_tautau OP)
  - (  cw * Fw * (U_wD OP * yD + U_wtau OP * ytau)
     + cpi * Fpi * (U_piD OP * yD + U_pitau OP * ytau)
     + cmu * Fmu * (U_muD OP * yD + U_mutau OP * ytau))
  - (1 / 2) * (  LQ_ww L * Fw * Fw + LQ_pipi L * Fpi * Fpi + LQ_mumu L * Fmu * Fmu
               + 2 * LQ_wpi L * Fw * Fpi + 2 * LQ_wmu L * Fw * Fmu + 2 * LQ_pimu L * Fpi * Fmu).

(* Eq 6.1 (Master Stage 5 -> Stage 6 Macro Action Decomposition Theorem):
   When the collective OP constraints hold:
     H = h(X), U = r(X, Xhat), Q_{ab} = (1/B) sum_{b=1}^B F^a_b F^b_b,
   and cw = kw / sqrt(B), cpi = kpi / sqrt(B), cmu = kmu / sqrt(B),
   then FOR ALL conjugate fields L = (LamH, LamU, LamQ):
     S_collective_pair + S_AC_exponent + sum_{b=1}^B S_traj_single_exponent(b)
     = sum_{b=1}^B S_GA_expanded_RHS(b)   (EXACT LHS = RHS, zero discrepancy!) *)
Theorem eq12_macro_action_three_part_split
  (N M B : nat) (KB : KernelBlocks)
  (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : nat -> R)
  (OP : CollectiveOP) (L : ConjugateOP) :
  (0 < B)%nat ->
  let B_r := INR B in
  let cw := kw / sqrt B_r in
  let cpi := kpi / sqrt B_r in
  let cmu := kmu / sqrt B_r in
  H_DD OP = h_DD N KB (inv_sN^2) gamma w_R (p_w X) ->
  H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
  H_tautau OP = h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X) ->
  U_wD OP = r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
  U_wtau OP = r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
  U_piD OP = r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
  U_pitau OP = r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
  U_muD OP = r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
  U_mutau OP = r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
  B_r * Q_ww OP = sumN B (fun b => Fw b * Fw b) ->
  B_r * Q_pipi OP = sumN B (fun b => Fpi b * Fpi b) ->
  B_r * Q_mumu OP = sumN B (fun b => Fmu b * Fmu b) ->
  B_r * Q_wpi OP = sumN B (fun b => Fw b * Fpi b) ->
  B_r * Q_wmu OP = sumN B (fun b => Fw b * Fmu b) ->
  B_r * Q_pimu OP = sumN B (fun b => Fpi b * Fmu b) ->
  S_collective_pair B_r OP L +
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
  sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN B (fun b =>
    S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat).
Proof.
  intros HB; cbv zeta.
  intros Hdd Hdt Htt Hwd Hwt Hpd Hpt Hmd Hmt Hqww Hqpp Hqmm Hqwp Hqwm Hqpm.
  set (B_r := INR B) in *.
  assert (HBpos : 0 < B_r) by (unfold B_r; apply lt_0_INR; exact HB).
  assert (HsqrtB : sqrt B_r * sqrt B_r = B_r) by (apply sqrt_sqrt; lra).
  assert (HsqrtB_nz : sqrt B_r <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; exact HBpos).
  (* Rewrite each sample's S_GA_expanded_RHS via eq11 *)
  transitivity (sumN B (fun b =>
      (- (1 / 2) * (yD b)^2 * H_DD OP
       - (yD b) * (ytau b) * H_Dtau OP
       - (1 / 2) * (ytau b)^2 * H_tautau OP)
    + (- (kw / sqrt B_r * Fw b) * (yD b) * U_wD OP
       - (kw / sqrt B_r * Fw b) * (ytau b) * U_wtau OP
       - (kpi / sqrt B_r * Fpi b) * (yD b) * U_piD OP
       - (kpi / sqrt B_r * Fpi b) * (ytau b) * U_pitau OP
       - (kmu / sqrt B_r * Fmu b) * (yD b) * U_muD OP
       - (kmu / sqrt B_r * Fmu b) * (ytau b) * U_mutau OP)
    + (- (1 / 2) * (kw / sqrt B_r)^2 * (Fw b * Fw b) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
       - (1 / 2) * (kpi / sqrt B_r)^2 * (Fpi b * Fpi b) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
       - (1 / 2) * (kmu / sqrt B_r)^2 * (Fmu b * Fmu b) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
       - (kw / sqrt B_r) * (kpi / sqrt B_r) * (Fw b * Fpi b) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
       - (kw / sqrt B_r) * (kmu / sqrt B_r) * (Fw b * Fmu b) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
       - (kpi / sqrt B_r) * (kmu / sqrt B_r) * (Fpi b * Fmu b) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))).
  - (* Prove LHS = grouped sum *)
    unfold S_collective_pair, S_AC_exponent, S_traj_single_exponent.
    rewrite <- Hdd, <- Hdt, <- Htt, <- Hwd, <- Hwt, <- Hpd, <- Hpt, <- Hmd, <- Hmt.
    assert (Hlin_Q :
      sumN B (fun b =>
        - (1 / 2) * (  LQ_ww L * Fw b * Fw b + LQ_pipi L * Fpi b * Fpi b + LQ_mumu L * Fmu b * Fmu b
                     + 2 * LQ_wpi L * Fw b * Fpi b + 2 * LQ_wmu L * Fw b * Fmu b + 2 * LQ_pimu L * Fpi b * Fmu b)) =
      - (B_r / 2) * (  LQ_ww L * Q_ww OP + LQ_pipi L * Q_pipi OP + LQ_mumu L * Q_mumu OP
                     + 2 * LQ_wpi L * Q_wpi OP + 2 * LQ_wmu L * Q_wmu OP + 2 * LQ_pimu L * Q_pimu OP)).
    { transitivity (
        (- (1 / 2) * LQ_ww L) * sumN B (fun b => Fw b * Fw b) +
        (- (1 / 2) * LQ_pipi L) * sumN B (fun b => Fpi b * Fpi b) +
        (- (1 / 2) * LQ_mumu L) * sumN B (fun b => Fmu b * Fmu b) +
        (- LQ_wpi L) * sumN B (fun b => Fw b * Fpi b) +
        (- LQ_wmu L) * sumN B (fun b => Fw b * Fmu b) +
        (- LQ_pimu L) * sumN B (fun b => Fpi b * Fmu b)).
      - rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros; field.
      - rewrite <- Hqww, <- Hqpp, <- Hqmm, <- Hqwp, <- Hqwm, <- Hqpm; field. }
    assert (Hlin_F2 :
      sumN B (fun b =>
        - (1 / 2) * (kw / sqrt B_r)^2 * (Fw b * Fw b) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
        - (1 / 2) * (kpi / sqrt B_r)^2 * (Fpi b * Fpi b) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
        - (1 / 2) * (kmu / sqrt B_r)^2 * (Fmu b * Fmu b) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - (kw / sqrt B_r) * (kpi / sqrt B_r) * (Fw b * Fpi b) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
        - (kw / sqrt B_r) * (kmu / sqrt B_r) * (Fw b * Fmu b) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
        - (kpi / sqrt B_r) * (kmu / sqrt B_r) * (Fpi b * Fmu b) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) =
      - (1 / 2) * (  kw^2 * Q_ww OP * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                   + kpi^2 * Q_pipi OP * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                   + kmu^2 * Q_mumu OP * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                   + 2 * kw * kpi * Q_wpi OP * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                   + 2 * kw * kmu * Q_wmu OP * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                   + 2 * kpi * kmu * Q_pimu OP * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))).
    { set (Kww := blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)).
      set (Kpp := blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)).
      set (Kmm := blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)).
      set (Kwp := blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)).
      set (Kwm := blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)).
      set (Kpm := blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)).
      assert (Hsq_div : forall a b_v, (a / sqrt B_r) * (b_v / sqrt B_r) = (a * b_v) / B_r).
      { intros a b_v; unfold Rdiv.
        replace (a * / sqrt B_r * (b_v * / sqrt B_r))
           with ((a * b_v) * / (sqrt B_r * sqrt B_r)) by (field; exact HsqrtB_nz).
        rewrite HsqrtB; reflexivity. }
      transitivity (
        (- (1 / 2) * (kw * kw / B_r) * Kww) * sumN B (fun b => Fw b * Fw b) +
        (- (1 / 2) * (kpi * kpi / B_r) * Kpp) * sumN B (fun b => Fpi b * Fpi b) +
        (- (1 / 2) * (kmu * kmu / B_r) * Kmm) * sumN B (fun b => Fmu b * Fmu b) +
        (- (kw * kpi / B_r) * Kwp) * sumN B (fun b => Fw b * Fpi b) +
        (- (kw * kmu / B_r) * Kwm) * sumN B (fun b => Fw b * Fmu b) +
        (- (kpi * kmu / B_r) * Kpm) * sumN B (fun b => Fpi b * Fmu b)).
      - rewrite <- !sumN_scale_l, <- !sumN_plus; apply sumN_ext; intros b _.
        replace ((kw / sqrt B_r)^2) with ((kw / sqrt B_r) * (kw / sqrt B_r)) by ring.
        replace ((kpi / sqrt B_r)^2) with ((kpi / sqrt B_r) * (kpi / sqrt B_r)) by ring.
        replace ((kmu / sqrt B_r)^2) with ((kmu / sqrt B_r) * (kmu / sqrt B_r)) by ring.
        rewrite !Hsq_div; field; lra.
      - rewrite <- Hqww, <- Hqpp, <- Hqmm, <- Hqwp, <- Hqwm, <- Hqpm.
        field; lra. }
    set (t_hu := fun b =>
      - (1 / 2) * ((yD b)^2 * H_DD OP + 2 * yD b * ytau b * H_Dtau OP + (ytau b)^2 * H_tautau OP)
      - (  kw / sqrt B_r * Fw b * (U_wD OP * yD b + U_wtau OP * ytau b)
         + kpi / sqrt B_r * Fpi b * (U_piD OP * yD b + U_pitau OP * ytau b)
         + kmu / sqrt B_r * Fmu b * (U_muD OP * yD b + U_mutau OP * ytau b))).
    assert (Hsplit_lhs :
      sumN B (fun b =>
        t_hu b -
        (1 / 2) * (  LQ_ww L * Fw b * Fw b + LQ_pipi L * Fpi b * Fpi b + LQ_mumu L * Fmu b * Fmu b
                   + 2 * LQ_wpi L * Fw b * Fpi b + 2 * LQ_wmu L * Fw b * Fmu b + 2 * LQ_pimu L * Fpi b * Fmu b)) =
      sumN B t_hu +
      sumN B (fun b =>
        - (1 / 2) * (  LQ_ww L * Fw b * Fw b + LQ_pipi L * Fpi b * Fpi b + LQ_mumu L * Fmu b * Fmu b
                     + 2 * LQ_wpi L * Fw b * Fpi b + 2 * LQ_wmu L * Fw b * Fmu b + 2 * LQ_pimu L * Fpi b * Fmu b))).
    { rewrite <- sumN_plus; apply sumN_ext; intros; field. }
    unfold t_hu in Hsplit_lhs.
    rewrite Hsplit_lhs, Hlin_Q.
    assert (Hsplit_rhs :
      sumN B (fun b =>
        ((- (1 / 2) * (yD b)^2 * H_DD OP - yD b * ytau b * H_Dtau OP - (1 / 2) * (ytau b)^2 * H_tautau OP) +
         (- (kw / sqrt B_r * Fw b) * yD b * U_wD OP - (kw / sqrt B_r * Fw b) * ytau b * U_wtau OP
          - (kpi / sqrt B_r * Fpi b) * yD b * U_piD OP - (kpi / sqrt B_r * Fpi b) * ytau b * U_pitau OP
          - kmu / sqrt B_r * Fmu b * yD b * U_muD OP - (kmu / sqrt B_r * Fmu b) * ytau b * U_mutau OP)) +
        (- (1 / 2) * (kw / sqrt B_r)^2 * (Fw b * Fw b) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
         - (1 / 2) * (kpi / sqrt B_r)^2 * (Fpi b * Fpi b) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
         - (1 / 2) * (kmu / sqrt B_r)^2 * (Fmu b * Fmu b) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
         - kw / sqrt B_r * (kpi / sqrt B_r) * (Fw b * Fpi b) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
         - kw / sqrt B_r * (kmu / sqrt B_r) * (Fw b * Fmu b) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
         - kpi / sqrt B_r * (kmu / sqrt B_r) * (Fpi b * Fmu b) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) =
      sumN B (fun b =>
        (- (1 / 2) * (yD b)^2 * H_DD OP - yD b * ytau b * H_Dtau OP - (1 / 2) * (ytau b)^2 * H_tautau OP) +
        (- (kw / sqrt B_r * Fw b) * yD b * U_wD OP - (kw / sqrt B_r * Fw b) * ytau b * U_wtau OP
         - (kpi / sqrt B_r * Fpi b) * yD b * U_piD OP - (kpi / sqrt B_r * Fpi b) * ytau b * U_pitau OP
         - kmu / sqrt B_r * Fmu b * yD b * U_muD OP - (kmu / sqrt B_r * Fmu b) * ytau b * U_mutau OP)) +
      sumN B (fun b =>
        - (1 / 2) * (kw / sqrt B_r)^2 * (Fw b * Fw b) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
        - (1 / 2) * (kpi / sqrt B_r)^2 * (Fpi b * Fpi b) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
        - (1 / 2) * (kmu / sqrt B_r)^2 * (Fmu b * Fmu b) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - kw / sqrt B_r * (kpi / sqrt B_r) * (Fw b * Fpi b) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
        - kw / sqrt B_r * (kmu / sqrt B_r) * (Fw b * Fmu b) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
        - kpi / sqrt B_r * (kmu / sqrt B_r) * (Fpi b * Fmu b) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
      by apply sumN_plus.
    rewrite Hsplit_rhs, Hlin_F2.
    assert (Hhu_eq :
      sumN B (fun b =>
        - (1 / 2) * ((yD b)^2 * H_DD OP + 2 * yD b * ytau b * H_Dtau OP + (ytau b)^2 * H_tautau OP)
        - (  kw / sqrt B_r * Fw b * (U_wD OP * yD b + U_wtau OP * ytau b)
           + kpi / sqrt B_r * Fpi b * (U_piD OP * yD b + U_pitau OP * ytau b)
           + kmu / sqrt B_r * Fmu b * (U_muD OP * yD b + U_mutau OP * ytau b))) =
      sumN B (fun b =>
        (- (1 / 2) * (yD b)^2 * H_DD OP - yD b * ytau b * H_Dtau OP - (1 / 2) * (ytau b)^2 * H_tautau OP) +
        (- (kw / sqrt B_r * Fw b) * yD b * U_wD OP - (kw / sqrt B_r * Fw b) * ytau b * U_wtau OP
         - (kpi / sqrt B_r * Fpi b) * yD b * U_piD OP - (kpi / sqrt B_r * Fpi b) * ytau b * U_pitau OP
         - kmu / sqrt B_r * Fmu b * yD b * U_muD OP - (kmu / sqrt B_r * Fmu b) * ytau b * U_mutau OP))).
    { apply sumN_ext; intros; field; exact HsqrtB_nz. }
    rewrite Hhu_eq; field; exact HsqrtB_nz.
  - (* Prove grouped sum = sum_b S_GA_expanded_RHS *)
    apply sumN_ext; intros b _.
    rewrite (eq11_S_GA_grouped_by_order_parameters
               N M KB (kw / sqrt B_r) (Fw b) (yD b) inv_sN gamma
               (kpi / sqrt B_r) (Fpi b) (kmu / sqrt B_r) (Fmu b) (ytau b) inv_sM w_R X Xhat).
    rewrite <- Hdd, <- Hdt, <- Htt, <- Hwd, <- Hwt, <- Hpd, <- Hpt, <- Hmd, <- Hmt.
    field; exact HsqrtB_nz.
Qed.
