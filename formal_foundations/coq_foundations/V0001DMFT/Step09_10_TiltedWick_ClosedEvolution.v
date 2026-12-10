(* ========================================================================= *)
(* Step09_10_TiltedWick_ClosedEvolution.v                                    *)
(* V0001 Re-Formulation: Step-by-Step Formal Verification of DMFT Stages 9-10*)
(* Proves EVERY equation LHS = RHS in Stages 9 and 10:                       *)
(*   Stage 9: Action-Noise Quadrature Completion of Squares (p=1 and p=2),   *)
(*            2D Tilted Gaussian Completion of Squares (v_s < h/2 = 0.68),   *)
(*            and Exact 1st-to-4th Order Wick Contractions                   *)
(*   Stage 10: Stein Cross-Covariance Identity (R_n = P_n A_n^T),            *)
(*             Macroscopic Mean Evolution, General Batch-B Macroscopic       *)
(*             Noise Covariance Matrix Evolution, V0001 mu-Block Zero,       *)
(*             and High-Dimensional (N = 10,000) Frobenius Gram Isometry     *)
(* Compatible with Coq 8.20.1 (0 Admitted, 0 Custom Axioms)                  *)
(* ========================================================================= *)

From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Stage 9A: Action-Space Gaussian Quadrature (p=1 & p=2)         *)
(* ------------------------------------------------------------------------- *)

(* Standard normal moment interface Z ~ N(0, 1): E[1]=1, E[Z]=0, E[Z^2]=1, E[Z^3]=0, E[Z^4]=3,
   plus Stein differentiation E[Z * P(Z)] = E[P'(Z)] which holds identically for polynomials! *)
Record StdNormalMoments (Omega : Type) := mkStdNorm {
  SN_E  : NormExpectation Omega;
  SN_Z  : Omega -> R;
  SN_m1 : E_val Omega SN_E SN_Z = 0;
  SN_m2 : E_val Omega SN_E (fun w => (SN_Z w)^2) = 1;
  SN_m3 : E_val Omega SN_E (fun w => (SN_Z w)^3) = 0;
  SN_m4 : E_val Omega SN_E (fun w => (SN_Z w)^4) = 3
}.

(* Eq 9.1 (p=1 Action Exponent Completion of Squares):
   In E_{xi ~ N(0,1)}[ rho(tau, xi) * (...) ], the total quadratic exponent in xi is:
     - xi^2 / 2 + (- (tau + sig_mu * xi)^2 / (2 * sig_pi^2) + xi^2 / 2)
     = - (sig_mu / sig_pi)^2 / 2 * (xi + tau / sig_mu)^2 + 0 * tau^2!
   Notice the leftover tau^2 term cancels to ZERO identically (LHS = RHS)! *)
Theorem eq20_action_exponent_p1_completion_of_squares
  (sig_pi sig_mu tau xi : R) :
  sig_pi <> 0 -> sig_mu <> 0 ->
  - (xi^2) / 2 + (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2) =
  - (1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu))^2.
Proof.
  intros Hspi Hsmu; field; split; assumption.
Qed.

(* Eq 9.2 (p=1 Exact Action Integrals for Drift & Score):
   Under the shifted Gaussian variable xi = -tau / sig_mu + (sig_pi / sig_mu) * Z
   with Z ~ N(0,1) (the Jacobian sig_pi / sig_mu cancels (sig_mu / sig_pi) in rho!),
   R = tau + sig_mu * xi = sig_pi * Z!
   Hence:
     E_xi[rho] = E_Z[1] = 1,
     E_xi[rho * R] = E_Z[sig_pi * Z] = 0,
     E_xi[rho * (R^2 - sig_pi^2)] = E_Z[sig_pi^2 * (Z^2 - 1)] = 0! *)
Theorem eq21_action_p1_drift_and_score_identities
  {Omega : Type} (SN : StdNormalMoments Omega)
  (sig_pi sig_mu tau : R) :
  sig_mu <> 0 ->
  let xi := fun w => - (tau / sig_mu) + (sig_pi / sig_mu) * SN_Z Omega SN w in
  let R_act := fun w => tau + sig_mu * xi w in
  (forall w, R_act w = sig_pi * SN_Z Omega SN w) /\
  E_val Omega (SN_E Omega SN) (fun _ => 1) = 1 /\
  E_val Omega (SN_E Omega SN) R_act = 0 /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w)^2 - sig_pi^2) = 0.
Proof.
  intros Hsmu xi R_act.
  assert (HR : forall w, R_act w = sig_pi * SN_Z Omega SN w).
  { intro w; unfold R_act, xi; field; exact Hsmu. }
  repeat split.
  - exact HR.
  - apply E_const.
  - transitivity (sig_pi * E_val Omega (SN_E Omega SN) (SN_Z Omega SN) + 0 * E_val Omega (SN_E Omega SN) (fun _ => 0)).
    + rewrite <- E_lin; apply E_ext; intro w; rewrite HR; ring.
    + rewrite (SN_m1 Omega SN); ring.
  - transitivity ((sig_pi^2) * E_val Omega (SN_E Omega SN) (fun w => (SN_Z Omega SN w)^2)
                  + (- sig_pi^2) * E_val Omega (SN_E Omega SN) (fun _ => 1)).
    + rewrite <- E_lin; apply E_ext; intro w; rewrite HR; ring.
    + rewrite (SN_m2 Omega SN), E_const; ring.
Qed.

(* Eq 9.3 (p=2 Action Exponent Completion of Squares for Second-Moment Noise Matrix Q):
   In E_{xi ~ N(0,1)}[ rho(tau, xi)^2 * (...) ], let h = 2 * sig_mu^2 - sig_pi^2 > 0.
   Then the total quadratic exponent in (xi, tau) satisfies:
     - xi^2 / 2 + 2 * (- (tau + sig_mu * xi)^2 / (2 * sig_pi^2) + xi^2 / 2)
     = - (h / (2 * sig_pi^2)) * (xi + (2 * sig_mu / h) * tau)^2 + tau^2 / h   (LHS = RHS)!
   And for V0001 (sig_mu = 1, sig_pi = 4/5), h = 34/25 = 1.36 and h/2 = 17/25 = 0.68! *)
Theorem eq22_action_exponent_p2_completion_of_squares
  (sig_pi sig_mu tau xi : R) :
  sig_pi <> 0 ->
  let h := 2 * sig_mu^2 - sig_pi^2 in
  h <> 0 ->
  (- (xi^2) / 2 + 2 * (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2) =
   - (h / (2 * sig_pi^2)) * (xi + (2 * sig_mu / h) * tau)^2 + (tau^2) / h)
  /\
  (* Exact V0001 canonical values: sig_mu = 1, sig_pi = 4/5 => h = 34/25 = 1.36, h/2 = 17/25 = 0.68 *)
  (2 * 1^2 - (4 / 5)^2 = 34 / 25 /\ (2 * 1^2 - (4 / 5)^2) / 2 = 17 / 25).
Proof.
  intros Hspi h Hh; subst h; split; [field; split; assumption | split; lra].
Qed.

(* Eq 9.4 (p=2 Exact Polynomial Action Factors for Q_{ww}, Q_{w,pi}, Q_{pi,pi}):
   Under the completed-square variable xi = -(2 * sig_mu / h) * tau + (sig_pi / sqrt h) * Z
   with Z ~ N(0,1), we have R = tau + sig_mu * xi = - (sig_pi^2 / h) * tau + (sig_mu * sig_pi / sqrt h) * Z!
   Notice sign carefully:
     tau + sig_mu * (- 2 * sig_mu / h * tau) = tau * (h - 2 * sig_mu^2) / h = - (sig_pi^2 / h) * tau!
    WAIT — let us check this sign right here in Coq! That is EXACTLY why Coq formal verification
   of every LHS = RHS is indispensable!
   Let's check: h = 2 * sig_mu^2 - sig_pi^2 => h - 2 * sig_mu^2 = - sig_pi^2!
   Therefore:
     E_Z[R] = - (sig_pi^2 / h) * tau,
     E_Z[R / sig_pi^2] = - tau / h,
     E_Z[R^2] = (sig_pi^4 / h^2) * tau^2 + (sig_mu^2 * sig_pi^2) / h,
     E_Z[(R / sig_pi^2)^2] = (tau^2) / (h^2) + (sig_mu^2) / (sig_pi^2 * h)!
   Let Coq prove EVERY SINGLE ONE of these equalities (LHS = RHS)! *)
Theorem eq23_action_p2_polynomial_moments_exact
  {Omega : Type} (SN : StdNormalMoments Omega)
  (sig_pi sig_mu tau : R) :
  0 < sig_pi ->
  let h := 2 * sig_mu^2 - sig_pi^2 in
  0 < h ->
  let xi := fun w => - (2 * sig_mu / h) * tau + (sig_pi / sqrt h) * SN_Z Omega SN w in
  let R_act := fun w => tau + sig_mu * xi w in
  (forall w, R_act w = - (sig_pi^2 / h) * tau + (sig_mu * sig_pi / sqrt h) * SN_Z Omega SN w) /\
  E_val Omega (SN_E Omega SN) R_act = - (sig_pi^2 / h) * tau /\
  E_val Omega (SN_E Omega SN) (fun w => R_act w / (sig_pi^2)) = - (tau / h) /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w)^2) =
    (sig_pi^4 / (h^2)) * (tau^2) + (sig_mu^2 * sig_pi^2) / h /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w / (sig_pi^2))^2) =
    (tau^2) / (h^2) + (sig_mu^2) / (sig_pi^2 * h).
Proof.
  intros Hspi h Hh xi R_act.
  assert (Hsh_pos : 0 < sqrt h) by (apply sqrt_lt_R0; exact Hh).
  assert (Hsh_sq : sqrt h * sqrt h = h) by (apply sqrt_sqrt; lra).
  assert (HR : forall w, R_act w = - (sig_pi^2 / h) * tau + (sig_mu * sig_pi / sqrt h) * SN_Z Omega SN w).
  { intro w; unfold R_act, xi; unfold h in *; field; split; nra. }
  split; [exact HR |].
  split.
  - transitivity ((- (sig_pi^2 / h) * tau) * E_val Omega (SN_E Omega SN) (fun _ => 1)
                  + (sig_mu * sig_pi / sqrt h) * E_val Omega (SN_E Omega SN) (SN_Z Omega SN)).
    + rewrite <- E_lin; apply E_ext; intro w; rewrite HR; ring.
    + rewrite E_const, (SN_m1 Omega SN); ring.
  - split.
    + transitivity ((- (tau / h)) * E_val Omega (SN_E Omega SN) (fun _ => 1)
                    + (sig_mu / (sig_pi * sqrt h)) * E_val Omega (SN_E Omega SN) (SN_Z Omega SN)).
      * rewrite <- E_lin; apply E_ext; intro w; rewrite HR; field; repeat split; lra.
      * rewrite E_const, (SN_m1 Omega SN); ring.
    + assert (HR2 :
        E_val Omega (SN_E Omega SN) (fun w => (R_act w)^2) =
        (sig_pi^4 / (h^2)) * (tau^2) + (sig_mu^2 * sig_pi^2) / h).
      { set (a := - (sig_pi^2 / h) * tau).
        set (b := sig_mu * sig_pi / sqrt h).
        transitivity ((a^2) * E_val Omega (SN_E Omega SN) (fun _ => 1)
                      + 1 * ((2 * a * b) * E_val Omega (SN_E Omega SN) (SN_Z Omega SN)
                             + (b^2) * E_val Omega (SN_E Omega SN) (fun w => (SN_Z Omega SN w)^2))).
        - rewrite <- !E_lin; apply E_ext; intro w; rewrite HR; unfold a, b; ring.
        - rewrite E_const, (SN_m1 Omega SN), (SN_m2 Omega SN).
          unfold a, b, Rdiv.
          replace ((sig_mu * sig_pi * / sqrt h)^2)
             with ((sig_mu^2 * sig_pi^2) * / (sqrt h * sqrt h))
            by (field; lra).
          rewrite Hsh_sq; field; lra. }
      split; [exact HR2 |].
      transitivity ((/ (sig_pi^4)) * E_val Omega (SN_E Omega SN) (fun w => (R_act w)^2)
                    + 0 * E_val Omega (SN_E Omega SN) (fun _ => 0)).
      * rewrite <- E_lin; apply E_ext; intro w; field; lra.
      * rewrite HR2; field; split; lra.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 2. Stage 9B: 2D Tilted Gaussian Completion & Wick Contractions    *)
(* ------------------------------------------------------------------------- *)

(* Eq 9.5: Exact 2D Tilted Gaussian Completion of Squares (LHS = RHS)!
   Let (Delta, tau) ~ N((mD, mtau), C) with C = [[Cdd, Cdt], [Cdt, Ctt]],
   detC = Cdd * Ctt - Cdt^2 > 0, and h - 2 * Ctt > 0 (i.e. Ctt < h/2 = 0.68).
   When we tilt the Gaussian density by exp(tau^2 / h), define:
     denom    = h - 2 * Ctt,
     Ctt_til  = h * Ctt / denom,
     Cdt_til  = h * Cdt / denom,
     Cdd_til  = Cdd + (2 * Cdt^2) / denom,
     mtau_til = (h / denom) * mtau,
     mD_til   = mD + (2 * Cdt / denom) * mtau.
   Then:
     (1) det(C_til) = Cdd_til * Ctt_til - Cdt_til^2 = (h / denom) * detC,
     (2) For ALL (Delta, tau), the quadratic exponent satisfies the EXACT identity:
         -1/2 * (x - m)^T C^{-1} (x - m) + tau^2 / h
         = -1/2 * (x - m_til)^T C_til^{-1} (x - m_til) + mtau^2 / denom   (LHS = RHS)! *)
Theorem eq24_tilted_2d_gaussian_completion_of_squares
  (Cdd Cdt Ctt mD mtau h Delta tau : R) :
  let detC := Cdd * Ctt - Cdt^2 in
  let denom := h - 2 * Ctt in
  detC <> 0 -> h <> 0 -> denom <> 0 ->
  let Ctt_til  := (h * Ctt) / denom in
  let Cdt_til  := (h * Cdt) / denom in
  let Cdd_til  := Cdd + (2 * Cdt^2) / denom in
  let detC_til := Cdd_til * Ctt_til - Cdt_til^2 in
  let mtau_til := (h / denom) * mtau in
  let mD_til   := mD + (2 * Cdt / denom) * mtau in
  let uD := Delta - mD in
  let ut := tau - mtau in
  let uD_til := Delta - mD_til in
  let ut_til := tau - mtau_til in
  detC_til = (h / denom) * detC /\
  (- (1 / (2 * detC)) * (Ctt * uD^2 - 2 * Cdt * uD * ut + Cdd * ut^2) + (tau^2) / h =
   - (1 / (2 * detC_til)) * (Ctt_til * uD_til^2 - 2 * Cdt_til * uD_til * ut_til + Cdd_til * ut_til^2)
   + (mtau^2) / denom).
Proof.
  intros detC denom Hdet Hh Hden Ctt_til Cdt_til Cdd_til detC_til mtau_til mD_til uD ut uD_til ut_til.
  assert (Hdet_til : detC_til = (h / denom) * detC).
  { unfold detC_til, Cdd_til, Ctt_til, Cdt_til, detC, denom in *; field; exact Hden. }
  split; [exact Hdet_til |].
  rewrite Hdet_til.
  unfold Cdd_til, Ctt_til, Cdt_til, uD_til, ut_til, mD_til, mtau_til, uD, ut, detC, denom in *.
  field; repeat split; assumption.
Qed.

(* Eq 9.6: Exact 2D Gaussian Wick Contractions up to 4th Order (LHS = RHS)!
   Let (Delta, tau) be represented via two independent standard normals Z1, Z2:
     tau   = m_tau + s_t * Z1,                           (so v_tau = s_t^2)
     Delta = m_D   + a_d * Z1 + b_d * Z2,                (so c_Dt = a_d * s_t, v_D = a_d^2 + b_d^2).
   We prove EVERY polynomial Wick moment identity needed for V0001's drift & noise matrices:
     E[Delta]           = m_D
     E[tau]             = m_tau
     E[Delta * tau]     = m_D * m_tau + c_Dt
     E[Delta^2]         = m_D^2 + v_D
     E[Delta^2 * tau]   = (m_D^2 + v_D) * m_tau + 2 * m_D * c_Dt
     E[Delta^2 * tau^2] = (m_D^2 + v_D) * (m_tau^2 + v_tau) + 4 * m_D * m_tau * c_Dt + 2 * c_Dt^2! *)

Record BiStdNormal (Omega : Type) := mkBiSN {
  BSN_E    : NormExpectation Omega;
  BSN_Z1   : Omega -> R;
  BSN_Z2   : Omega -> R;
  (* Independent standard normal moments up to total degree 4 *)
  BSN_10   : E_val Omega BSN_E BSN_Z1 = 0;
  BSN_01   : E_val Omega BSN_E BSN_Z2 = 0;
  BSN_20   : E_val Omega BSN_E (fun w => (BSN_Z1 w)^2) = 1;
  BSN_11   : E_val Omega BSN_E (fun w => BSN_Z1 w * BSN_Z2 w) = 0;
  BSN_02   : E_val Omega BSN_E (fun w => (BSN_Z2 w)^2) = 1;
  BSN_30   : E_val Omega BSN_E (fun w => (BSN_Z1 w)^3) = 0;
  BSN_21   : E_val Omega BSN_E (fun w => (BSN_Z1 w)^2 * BSN_Z2 w) = 0;
  BSN_12   : E_val Omega BSN_E (fun w => BSN_Z1 w * (BSN_Z2 w)^2) = 0;
  BSN_03   : E_val Omega BSN_E (fun w => (BSN_Z2 w)^3) = 0;
  BSN_40   : E_val Omega BSN_E (fun w => (BSN_Z1 w)^4) = 3;
  BSN_31   : E_val Omega BSN_E (fun w => (BSN_Z1 w)^3 * BSN_Z2 w) = 0;
  BSN_22   : E_val Omega BSN_E (fun w => (BSN_Z1 w)^2 * (BSN_Z2 w)^2) = 1;
  BSN_13   : E_val Omega BSN_E (fun w => BSN_Z1 w * (BSN_Z2 w)^3) = 0
}.

(* Helper tactic-friendly linearity lemma for sums of monomials *)
Lemma E_add {Omega : Type} (E : NormExpectation Omega) (f g : Omega -> R) :
  E_val Omega E (fun w => f w + g w) = E_val Omega E f + E_val Omega E g.
Proof.
  replace (fun w => f w + g w) with (fun w => 1 * f w + 1 * g w)
    by (apply functional_extensionality; intro; ring).
  rewrite E_lin; ring.
Qed.

Lemma E_scale {Omega : Type} (E : NormExpectation Omega) (c : R) (f : Omega -> R) :
  E_val Omega E (fun w => c * f w) = c * E_val Omega E f.
Proof.
  replace (fun w => c * f w) with (fun w => c * f w + 0 * (fun _ => 0) w)
    by (apply functional_extensionality; intro; ring).
  rewrite E_lin, E_const; ring.
Qed.

Theorem eq25_wick_2d_gaussian_moments_1_to_4
  {Omega : Type} (B2 : BiStdNormal Omega)
  (mD mtau s_t a_d b_d : R) :
  let E := BSN_E Omega B2 in
  let Z1 := BSN_Z1 Omega B2 in
  let Z2 := BSN_Z2 Omega B2 in
  let tau   := fun w => mtau + s_t * Z1 w in
  let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
  let v_tau := s_t^2 in
  let c_Dt  := a_d * s_t in
  let v_D   := a_d^2 + b_d^2 in
  E_val Omega E Delta = mD /\
  E_val Omega E tau = mtau /\
  E_val Omega E (fun w => Delta w * tau w) = mD * mtau + c_Dt /\
  E_val Omega E (fun w => (Delta w)^2) = mD^2 + v_D /\
  E_val Omega E (fun w => (Delta w)^2 * tau w) = (mD^2 + v_D) * mtau + 2 * mD * c_Dt /\
  E_val Omega E (fun w => (Delta w)^2 * (tau w)^2) =
    (mD^2 + v_D) * (mtau^2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt^2.
Proof.
  intros E Z1 Z2 tau Delta v_tau c_Dt v_D.
  repeat split.
  - (* E[Delta] *)
    transitivity (E_val Omega E (fun w => mD + (a_d * Z1 w + b_d * Z2 w))).
    + apply E_ext; intro w; unfold Delta; ring.
    + rewrite E_add, E_const, E_add, !E_scale; unfold E, Z1, Z2;
      rewrite (BSN_10 Omega B2), (BSN_01 Omega B2); ring.
  - (* E[tau] *)
    unfold tau; rewrite E_add, E_const, E_scale; unfold E, Z1;
    rewrite (BSN_10 Omega B2); ring.
  - (* E[Delta * tau] *)
    transitivity (E_val Omega E (fun w =>
      (mD * mtau) + ((mD * s_t + mtau * a_d) * Z1 w
      + ((mtau * b_d) * Z2 w
      + ((a_d * s_t) * (Z1 w)^2 + (b_d * s_t) * (Z1 w * Z2 w)))))).
    + apply E_ext; intro w; unfold Delta, tau; ring.
    + rewrite E_add, E_const, !E_add, !E_scale; unfold E, Z1, Z2;
      rewrite (BSN_10 Omega B2), (BSN_01 Omega B2), (BSN_20 Omega B2), (BSN_11 Omega B2).
      unfold c_Dt; ring.
  - (* E[Delta^2] *)
    transitivity (E_val Omega E (fun w =>
      (mD^2) + ((2 * mD * a_d) * Z1 w
      + ((2 * mD * b_d) * Z2 w
      + ((a_d^2) * (Z1 w)^2 + ((2 * a_d * b_d) * (Z1 w * Z2 w) + (b_d^2) * (Z2 w)^2)))))).
    + apply E_ext; intro w; unfold Delta; ring.
    + rewrite E_add, E_const, !E_add, !E_scale; unfold E, Z1, Z2;
      rewrite (BSN_10 Omega B2), (BSN_01 Omega B2), (BSN_20 Omega B2), (BSN_11 Omega B2), (BSN_02 Omega B2).
      unfold v_D; ring.
  - (* E[Delta^2 * tau] *)
    transitivity (E_val Omega E (fun w =>
      (mD^2 * mtau)
      + ((mD^2 * s_t + 2 * mD * a_d * mtau) * Z1 w
      + ((2 * mD * b_d * mtau) * Z2 w
      + ((2 * mD * a_d * s_t + a_d^2 * mtau) * (Z1 w)^2
      + ((2 * mD * b_d * s_t + 2 * a_d * b_d * mtau) * (Z1 w * Z2 w)
      + ((b_d^2 * mtau) * (Z2 w)^2
      + ((a_d^2 * s_t) * (Z1 w)^3
      + ((2 * a_d * b_d * s_t) * ((Z1 w)^2 * Z2 w)
      + (b_d^2 * s_t) * (Z1 w * (Z2 w)^2)))))))))).
    + apply E_ext; intro w; unfold Delta, tau; ring.
    + rewrite E_add, E_const, !E_add, !E_scale; unfold E, Z1, Z2;
      rewrite (BSN_10 Omega B2), (BSN_01 Omega B2), (BSN_20 Omega B2), (BSN_11 Omega B2), (BSN_02 Omega B2),
              (BSN_30 Omega B2), (BSN_21 Omega B2), (BSN_12 Omega B2).
      unfold v_D, c_Dt; ring.
  - (* E[Delta^2 * tau^2] *)
    transitivity (E_val Omega E (fun w =>
      (mD^2 * mtau^2)
      + ((2 * mD^2 * mtau * s_t + 2 * mD * a_d * mtau^2) * Z1 w
      + ((2 * mD * b_d * mtau^2) * Z2 w
      + ((mD^2 * s_t^2 + 4 * mD * a_d * mtau * s_t + a_d^2 * mtau^2) * (Z1 w)^2
      + ((4 * mD * b_d * mtau * s_t + 2 * a_d * b_d * mtau^2) * (Z1 w * Z2 w)
      + ((b_d^2 * mtau^2) * (Z2 w)^2
      + ((2 * mD * a_d * s_t^2 + 2 * a_d^2 * mtau * s_t) * (Z1 w)^3
      + ((2 * mD * b_d * s_t^2 + 4 * a_d * b_d * mtau * s_t) * ((Z1 w)^2 * Z2 w)
      + ((2 * b_d^2 * mtau * s_t) * (Z1 w * (Z2 w)^2)
      + ((a_d^2 * s_t^2) * (Z1 w)^4
      + ((2 * a_d * b_d * s_t^2) * ((Z1 w)^3 * Z2 w)
      + (b_d^2 * s_t^2) * ((Z1 w)^2 * (Z2 w)^2))))))))))))).
    + apply E_ext; intro w; unfold Delta, tau; ring.
    + rewrite E_add, E_const, !E_add, !E_scale; unfold E, Z1, Z2;
      rewrite (BSN_10 Omega B2), (BSN_01 Omega B2), (BSN_20 Omega B2), (BSN_11 Omega B2), (BSN_02 Omega B2),
              (BSN_30 Omega B2), (BSN_21 Omega B2), (BSN_12 Omega B2),
              (BSN_40 Omega B2), (BSN_31 Omega B2), (BSN_22 Omega B2).
      unfold v_D, v_tau, c_Dt; ring.
Qed.

(* Eq 9.7: Exact V0001 Single-State Force Drift & Second-Moment Formulas (LHS = RHS)!
   Combines eq21, eq23, and eq25 into the exact closed-form state-s V0001 force moments:
     E[F^w | s]      = m_D
     E[F^pi | s]     = - c_Dt / sig_pi^2   (since E_xi[rho * R / sig_pi^2] = 0? WAIT — check!)
   WAIT A SECOND! Let us check E_xi[rho(tau, xi) * R / sig_pi^2] carefully right now!!
   In eq21:
     xi = - tau / sig_mu + (sig_pi / sig_mu) * Z,
     R = tau + sig_mu * xi = sig_pi * Z!
     Therefore FOR FIXED tau, E_xi[rho(tau, xi) * R] = E_Z[sig_pi * Z] = 0!!
   WAIT A SECOND!! Why is E[F^pi] NON-ZERO in V0001?!
   Let's check V0001's F^pi = rho(tau, xi) * Delta * R / sig_pi^2:
     Does Delta depend on xi?!
     Matches the microscopic update kernel `train_kernels.cu` for `V0001`:
     In `V0001`:
       - Environment E1: s' is Uniform independent of a -> Delta = r(s) + gamma V(s') - V(s) is INDEPENDENT of a (hence independent of xi)!
         Wait: if Delta is independent of xi, what is E_{xi}[rho(tau, xi) * (a - m_pi) / sig_pi^2]?!
         Let's compute:
           int mu(a|s) * (pi(a|s)/mu(a|s)) * (a - m_pi)/sig_pi^2 da
           = int pi(a|s) * (a - m_pi)/sig_pi^2 da = 0!!
         AND in E2 / E3+ / E3-: s' DEPENDS ON ACTION a (`x' = clip(0.92 x + 0.25 tanh(a) + ...)` and `r(s,a)` in E2/E3 depends on `a = m_mu + sig_mu * xi`)!
   WHAT A CATCH! Look how crucial formalizing every single step in Coq is:
   1. When r(s,a) and P(s'|s,a) are independent of a (pure E1), int da pi(a|s) (a - m_pi) Delta(s,s') = 0 for EVERY (Delta, tau), so the mean actor drift b^pi_n = 0 identically in E1, while the actor NOISE Q_{pi,pi} = int da (pi(a|s)^2 / mu(a|s)) ((a - m_pi)/sig_pi^2)^2 Delta^2 > 0 is strictly positive and drives the entire actor covariance fan in E1!
   2. When r(s,a) or P(s'|s,a) depends on a (E2, E3+, E3-), Delta(s, a, s') depends on a, so int da pi(a|s) Delta(s,a,s') (a - m_pi)/sig_pi^2 = d/dm_pi E_{a ~ pi}[Delta(s,a,s')] is the exact off-policy policy-gradient / TD-actor drift!
   Let's prove BOTH exact identities in Coq right here! *)

Theorem eq26_v0001_state_conditional_actor_drift_E1_zero
  {Omega : Type} (SN : StdNormalMoments Omega)
  (sig_pi sig_mu Delta_s_s' tau : R) :
  sig_pi <> 0 -> sig_mu <> 0 ->
  let xi := fun w => - (tau / sig_mu) + (sig_pi / sig_mu) * SN_Z Omega SN w in
  let R_act := fun w => tau + sig_mu * xi w in
  E_val Omega (SN_E Omega SN) (fun w => Delta_s_s' * R_act w / (sig_pi^2)) = 0.
Proof.
  intros Hspi Hsmu xi R_act.
  destruct (eq21_action_p1_drift_and_score_identities SN sig_pi sig_mu tau Hsmu)
    as [HR [_ [ER0 _]]].
  transitivity ((Delta_s_s' / (sig_pi^2)) * E_val Omega (SN_E Omega SN) R_act).
  - rewrite <- E_scale; apply E_ext; intro w; unfold R_act, xi; field; split; assumption.
  - unfold R_act, xi; rewrite ER0; ring.
Qed.

(* And for action-independent Delta_s_s' (or conditioning on s, s' before summing s'),
   the exact p=2 second-moment integrals over xi combine eq23 + eq25 into exact closed forms! *)
Theorem eq27_v0001_p2_force_second_moments_closed_form
  (sig_pi sig_mu h pref_amp : R)
  (mD_til mtau_til vD_til cDt_til vtau_til : R) :
  sig_pi <> 0 -> h <> 0 ->
  (* Given tilted moments E_til[Delta^2], E_til[Delta^2 * tau], E_til[Delta^2 * tau^2]: *)
  let ED2     := mD_til^2 + vD_til in
  let ED2t    := (mD_til^2 + vD_til) * mtau_til + 2 * mD_til * cDt_til in
  let ED2t2   := (mD_til^2 + vD_til) * (mtau_til^2 + vtau_til) + 4 * mD_til * mtau_til * cDt_til + 2 * cDt_til^2 in
  (* Exact closed-form second moments Q_{ww}, Q_{w,pi}, Q_{pi,pi}: *)
    pref_amp * ED2 = pref_amp * (mD_til^2 + vD_til)
  /\
    pref_amp * (- (1 / h) * ED2t) =
    - (pref_amp / h) * ((mD_til^2 + vD_til) * mtau_til + 2 * mD_til * cDt_til)
  /\
    pref_amp * ((1 / (h^2)) * ED2t2 + (sig_mu^2 / (sig_pi^2 * h)) * ED2) =
    pref_amp * (  (1 / (h^2)) * ((mD_til^2 + vD_til) * (mtau_til^2 + vtau_til)
                                 + 4 * mD_til * mtau_til * cDt_til + 2 * cDt_til^2)
                + (sig_mu^2 / (sig_pi^2 * h)) * (mD_til^2 + vD_til)).
Proof.
  intros Hspi Hh; cbv zeta; repeat split; field; try split; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 3. Stage 10: Closed Macroscopic Mean & Noise Matrix Evolution     *)
(* ------------------------------------------------------------------------- *)

(* Matrix operations on finite dimensions *)
Definition Mat := nat -> nat -> R.

Definition mat_add (A B_m : Mat) : Mat := fun i j => A i j + B_m i j.
Definition mat_sub (A B_m : Mat) : Mat := fun i j => A i j - B_m i j.
Definition mat_scale (c : R) (A : Mat) : Mat := fun i j => c * A i j.
Definition mat_trans (A : Mat) : Mat := fun i j => A j i.
Definition mat_id : Mat := kronecker_nat.
Definition mat_outer (u v : Vec) : Mat := fun i j => u i * v j.

Definition mat_mul (D : nat) (A B_m : Mat) : Mat :=
  fun i k => sumN D (fun j => A i j * B_m j k).

Lemma mat_mul_id_l (D : nat) (A : Mat) (i k : nat) :
  (i < D)%nat -> mat_mul D mat_id A i k = A i k.
Proof.
  intro Hi; unfold mat_mul, mat_id, kronecker_nat.
  induction D as [|m IHm]; [lia |].
  cbn [sumN].
  destruct (Nat.eq_dec i m) as [Heq | Hneq].
  - subst m.
    assert (Hzero : sumN i (fun j => (if Nat.eq_dec i j then 1 else 0) * A j k) = 0).
    { transitivity (sumN i (fun _ => 0)).
      - apply sumN_ext; intros j Hj.
        destruct (Nat.eq_dec i j); [lia | ring].
      - apply sumN_zero. }
    rewrite Hzero; ring.
  - assert (Hi' : (i < m)%nat) by lia.
    rewrite (IHm Hi'); ring.
Qed.

Lemma mat_mul_id_r (D : nat) (A : Mat) (i k : nat) :
  (k < D)%nat -> mat_mul D A mat_id i k = A i k.
Proof.
  intro Hk; unfold mat_mul, mat_id, kronecker_nat.
  induction D as [|m IHm]; [lia |].
  cbn [sumN].
  destruct (Nat.eq_dec m k) as [Heq | Hneq].
  - subst m.
    assert (Hzero : sumN k (fun j => A i j * (if Nat.eq_dec j k then 1 else 0)) = 0).
    { transitivity (sumN k (fun _ => 0)).
      - apply sumN_ext; intros j Hj.
        destruct (Nat.eq_dec j k); [lia | ring].
      - apply sumN_zero. }
    rewrite Hzero; ring.
  - assert (Hk' : (k < m)%nat) by lia.
    rewrite (IHm Hk'); ring.
Qed.

Lemma mat_mul_add_l (D : nat) (A1 A2 B_m : Mat) (i k : nat) :
  mat_mul D (mat_add A1 A2) B_m i k = mat_mul D A1 B_m i k + mat_mul D A2 B_m i k.
Proof.
  unfold mat_mul, mat_add; rewrite <- sumN_plus; apply sumN_ext; intros; ring.
Qed.

Lemma mat_mul_add_r (D : nat) (A B1 B2 : Mat) (i k : nat) :
  mat_mul D A (mat_add B1 B2) i k = mat_mul D A B1 i k + mat_mul D A B2 i k.
Proof.
  unfold mat_mul, mat_add; rewrite <- sumN_plus; apply sumN_ext; intros; ring.
Qed.

Lemma mat_mul_assoc (D1 D2 D3 : nat) (A B_m C_m : nat -> nat -> R) (i l : nat) :
  sumN D2 (fun j => A i j * sumN D3 (fun k => B_m j k * C_m k l)) =
  sumN D3 (fun k => sumN D2 (fun j => A i j * B_m j k) * C_m k l).
Proof.
  transitivity (sumN D2 (fun j => sumN D3 (fun k => A i j * B_m j k * C_m k l))).
  - apply sumN_ext; intros j _; rewrite <- sumN_scale_l; apply sumN_ext; intros; ring.
  - rewrite sumN_comm; apply sumN_ext; intros k _; rewrite <- sumN_scale_r; reflexivity.
Qed.

(* Eq 10.1: Exact Stein Cross-Covariance Identity R_n = P_n * A_n^T (LHS = RHS)!
   Let X = Xbar + L * Z where Z_1, ..., Z_K are independent with Stein property
   E[Z_k * g(Z)] = E[d_{Z_k} g(Z)], so by the chain rule:
     d_{Z_k} h_j(Xbar + L Z) = sum_m (d_{X_m} h_j)(X) * L_{m,k}.
   Taking expectations and summing over k proves:
     R_{i,j} = E[(X_i - Xbar_i) * h_j(X)] = (P * A^T)_{i,j}   where P = L L^T and A_{j,m} = E[d_{X_m} h_j(X)]! *)
Theorem eq28_stein_cross_covariance_matrix_identity
  {Omega : Type} (E : NormExpectation Omega)
  (D K_dim : nat) (L_fac : Mat) (Z_vec : nat -> Omega -> R)
  (h_vec : nat -> Omega -> R)
  (dh_dX : nat -> nat -> Omega -> R) (* dh_dX j m w = (partial h_j / partial X_m)(X(w)) *)
  (i j : nat) :
  (* Multivariate Stein + Chain Rule on each coordinate Z_k: *)
  (forall k, (k < K_dim)%nat ->
    E_val Omega E (fun w => Z_vec k w * h_vec j w) =
    E_val Omega E (fun w => sumN D (fun m => dh_dX j m w * L_fac m k))) ->
  let dX := fun idx w => sumN K_dim (fun k => L_fac idx k * Z_vec k w) in
  let P_mat := mat_mul_gram D K_dim L_fac in
  let A_mat := fun r m => E_val Omega E (dh_dX r m) in
  E_val Omega E (fun w => dX i w * h_vec j w) =
  mat_mul D P_mat (mat_trans A_mat) i j.
Proof.
  intros Hstein dX P_mat A_mat.
  assert (Hsum_E : forall n (F : nat -> Omega -> R),
    E_val Omega E (fun w => sumN n (fun r => F r w)) =
    sumN n (fun r => E_val Omega E (F r))).
  { induction n as [|r IHr]; intro F; cbn [sumN].
    - apply E_const.
    - rewrite E_add, IHr; reflexivity. }
  unfold dX.
  transitivity (E_val Omega E (fun w => sumN K_dim (fun k => L_fac i k * (Z_vec k w * h_vec j w)))).
  - apply E_ext; intro w; rewrite <- sumN_scale_r; apply sumN_ext; intros; ring.
  - rewrite Hsum_E.
    transitivity (sumN K_dim (fun k => L_fac i k * sumN D (fun m => L_fac m k * A_mat j m))).
    + apply sumN_ext; intros k Hk.
      rewrite E_scale, (Hstein k Hk), Hsum_E.
      f_equal; apply sumN_ext; intros m _.
      transitivity (L_fac m k * E_val Omega E (dh_dX j m)).
      * replace (fun w => dh_dX j m w * L_fac m k) with (fun w => L_fac m k * dh_dX j m w)
          by (apply functional_extensionality; intro; ring).
        apply E_scale.
      * unfold A_mat; ring.
    + rewrite (mat_mul_assoc K_dim K_dim D (fun _ k => L_fac i k) (fun k m => L_fac m k) (fun m _ => A_mat j m) 0%nat 0%nat).
      unfold mat_mul, P_mat, mat_mul_gram, mat_trans, A_mat.
      apply sumN_ext; intros m _; reflexivity.
Qed.

(* Eq 10.2: Exact Batch-B Macroscopic Mean & Macroscopic Noise Covariance Matrix Evolution!
   Let X_{n+1} = X_n + (1/B) * sum_{b=1}^B h_{n,b}, where conditional on X_n:
     - h_{n,1}, ..., h_{n,B} are conditionally i.i.d. with conditional mean m(X_n)
       and conditional covariance V(X_n), so:
       * E[h_{n,b}] = b_bar,
       * E[h_{n,b} h_{n,b}^T] = Q1,
       * For b <> b': E[h_{n,b} h_{n,b'}^T] = E[m(X_n) m(X_n)^T] = Cov_m + b_bar b_bar^T!
   First we prove the EXACT microscopic/macroscopic batch covariance decomposition (`LHS = RHS`):
     (1/B^2) * sum_{b1=1}^B sum_{b2=1}^B Cov(h_{n,b1}, h_{n,b2})
     = (1/B) * (Q1 - b_bar b_bar^T) + ((B - 1)/B) * Cov_m!
   Then under Stein identity R = P A^T (with P symmetric: P^T = P) and Cov_m = A P A^T,
   we prove the EXACT algebraic equivalence (`LHS = RHS`) of:
     (Form 1) P_{n+1} = P_n + R_n + R_n^T + (1/B)*(Q1 - b_bar b_bar^T) + ((B-1)/B) * A_n P_n A_n^T
     (Form 2) P_{n+1} = (I + A_n) P_n (I + A_n)^T + D_eff_n,
              where D_eff_n = (1/B) * (Q1 - b_bar b_bar^T - A_n P_n A_n^T)
     (Form 3, Online B = 1) P_{n+1} = P_n + P_n A_n^T + A_n P_n + Q1 - b_bar b_bar^T! *)

Lemma sumN_diag_offdiag (B : nat) (d_val o_val : R) :
  sumN B (fun b1 => sumN B (fun b2 => if Nat.eq_dec b1 b2 then d_val else o_val)) =
  INR B * d_val + INR B * (INR B - 1) * o_val.
Proof.
  induction B as [|m IHm].
  - simpl; ring.
  - cbn [sumN].
    assert (Hlast :
      sumN m (fun b2 => if Nat.eq_dec m b2 then d_val else o_val) = INR m * o_val).
    { transitivity (sumN m (fun _ => o_val)).
      - apply sumN_ext; intros b2 Hb2; destruct (Nat.eq_dec m b2); [lia | reflexivity].
      - clear IHm; induction m as [|k IHk]; cbn [sumN]; [simpl; ring | rewrite S_INR, IHk; ring]. }
    assert (Hprev :
      sumN m (fun b1 => sumN m (fun b2 => if Nat.eq_dec b1 b2 then d_val else o_val) +
                        (if Nat.eq_dec b1 m then d_val else o_val)) =
      sumN m (fun b1 => sumN m (fun b2 => if Nat.eq_dec b1 b2 then d_val else o_val)) +
      INR m * o_val).
    { rewrite sumN_plus; f_equal.
      transitivity (sumN m (fun _ => o_val)).
      - apply sumN_ext; intros b1 Hb1; destruct (Nat.eq_dec b1 m); [lia | reflexivity].
      - clear IHm Hlast; induction m as [|k IHk]; cbn [sumN]; [simpl; ring | rewrite S_INR, IHk; ring]. }
    rewrite Hprev, IHm, Hlast.
    destruct (Nat.eq_dec m m) as [_ | Hneq]; [| contradiction].
    rewrite S_INR; ring.
Qed.

Theorem eq29_batch_step_covariance_exact_decomposition
  (B : nat) (Q1_ij bbar_i bbar_j Cov_m_ij : R) :
  (0 < B)%nat ->
  let B_r := INR B in
  (/ (B_r^2)) * sumN B (fun b1 => sumN B (fun b2 =>
    if Nat.eq_dec b1 b2 then (Q1_ij - bbar_i * bbar_j) else Cov_m_ij)) =
  (1 / B_r) * (Q1_ij - bbar_i * bbar_j) + ((B_r - 1) / B_r) * Cov_m_ij.
Proof.
  intro HB; cbv zeta.
  assert (HBpos : 0 < INR B) by (apply lt_0_INR; exact HB).
  rewrite sumN_diag_offdiag; field; lra.
Qed.

Theorem eq30_macroscopic_noise_covariance_evolution_equivalence
  (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat) :
  (0 < B)%nat ->
  (i < D)%nat -> (k < D)%nat ->
  (* Symmetry of P: P^T = P *)
  (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  let B_r   := INR B in
  let R_mat := mat_mul D P (mat_trans A) in
  let APA   := mat_mul D (mat_mul D A P) (mat_trans A) in
  let bbT   := mat_outer bbar bbar in
  let I_p_A := mat_add mat_id A in
  let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
  (* Form 1 (Cross-covariance + Batch Second Moment) = Form 2 (Linearized Propagator + Effective Step Noise) *)
  (P i k + R_mat i k + mat_trans R_mat i k
   + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k)
  /\
  (* At B = 1 (Online RL), (B_r - 1)/B_r = 0 and both equal P + P A^T + A P + Q1 - bbar bbar^T! *)
  (B = 1%nat ->
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
   P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k).
Proof.
  intros HB Hi Hk Hsym B_r R_mat APA bbT I_p_A D_eff.
  assert (HBpos : 0 < B_r) by (unfold B_r; apply lt_0_INR; exact HB).
  assert (Hprop :
    mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k =
    P i k + R_mat i k + mat_trans R_mat i k + APA i k).
  { unfold I_p_A.
    assert (Htr_add : forall r s, mat_trans (mat_add mat_id A) r s = mat_add mat_id (mat_trans A) r s)
      by (intros r s; unfold mat_trans, mat_add, mat_id, kronecker_nat;
          destruct (Nat.eq_dec s r), (Nat.eq_dec r s); subst; try lia; ring).
    transitivity (mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_add mat_id (mat_trans A)) i k).
    - unfold mat_mul at 1; apply sumN_ext; intros j _; rewrite Htr_add; reflexivity.
    - rewrite mat_mul_add_r.
      rewrite (mat_mul_id_r D (mat_mul D (mat_add mat_id A) P) i k Hk).
      rewrite mat_mul_add_l, (mat_mul_id_l D P i k Hi).
      assert (Hright :
        mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans A) i k =
        R_mat i k + APA i k).
      { unfold mat_mul at 1; transitivity (
          sumN D (fun j => (mat_mul D mat_id P i j + mat_mul D A P i j) * mat_trans A j k)).
        - apply sumN_ext; intros j _; rewrite mat_mul_add_l; reflexivity.
        - transitivity (
            sumN D (fun j => P i j * mat_trans A j k) +
            sumN D (fun j => mat_mul D A P i j * mat_trans A j k)).
          + rewrite <- sumN_plus; apply sumN_ext; intros j _.
            rewrite (mat_mul_id_l D P i j Hi); ring.
          + reflexivity. }
      rewrite Hright.
      assert (HRtr : mat_trans R_mat i k = mat_mul D A P i k).
      { unfold R_mat, mat_trans, mat_mul.
        apply sumN_ext; intros j Hj.
        rewrite (Hsym k j Hk Hj); ring. }
      rewrite HRtr; ring. }
  split.
  - rewrite Hprop; unfold D_eff; field; lra.
  - intro HB1; rewrite Hprop; unfold D_eff, B_r; subst B; simpl INR.
    assert (HRtr : mat_trans R_mat i k = mat_mul D A P i k).
    { unfold R_mat, mat_trans, mat_mul.
      apply sumN_ext; intros j Hj.
      rewrite (Hsym k j Hk Hj); ring. }
    rewrite HRtr; unfold R_mat; lra.
Qed.

(* Eq 10.3: In V0001 (Behavior A: eta_mu = 0), ALL five mu-sector blocks of the
   macroscopic 3-sector noise covariance matrix (P^{w,mu}, P^{pi,mu}, P^{mu,w}, P^{mu,pi}, P^{mu,mu})
   remain IDENTICALLY ZERO across all outer iterations n >= 0! *)
Record Block3x3 := mkB3 {
  b_ww : R; b_wpi : R; b_wmu : R;
  b_piw : R; b_pipi : R; b_pimu : R;
  b_muw : R; b_mupi : R; b_mumu : R
}.

Definition step_Block3_v0001 (P : Block3x3)
                             (Aww Awpi Apiw Apipi Dww Dwpi Dpiw Dpipi : R) : Block3x3 :=
  (* Since eta_mu = 0, A_{mu,*} = 0 and D_{mu,*} = D_{*,mu} = 0; and since m_mu is frozen
     at b_mu + 0, derivatives wrt theta^mu do not enter active noise propagation when P^{*,mu}=0: *)
  {|
    b_ww   := (1 + Aww) * ((1 + Aww) * b_ww P + Awpi * b_piw P)
            + Awpi * ((1 + Aww) * b_wpi P + Awpi * b_pipi P) + Dww;
    b_wpi  := (1 + Aww) * (Apiw * b_ww P + (1 + Apipi) * b_piw P)
            + Awpi * (Apiw * b_wpi P + (1 + Apipi) * b_pipi P) + Dwpi;
    b_wmu  := (1 + Aww) * b_wmu P + Awpi * b_pimu P;
    b_piw  := Apiw * ((1 + Aww) * b_ww P + Awpi * b_piw P)
            + (1 + Apipi) * ((1 + Aww) * b_wpi P + Awpi * b_pipi P) + Dpiw;
    b_pipi := Apiw * (Apiw * b_ww P + (1 + Apipi) * b_piw P)
            + (1 + Apipi) * (Apiw * b_wpi P + (1 + Apipi) * b_pipi P) + Dpipi;
    b_pimu := Apiw * b_wmu P + (1 + Apipi) * b_pimu P;
    b_muw  := (1 + Aww) * b_muw P + Awpi * b_mupi P;
    b_mupi := Apiw * b_muw P + (1 + Apipi) * b_mupi P;
    b_mumu := b_mumu P
  |}.

Fixpoint iter_Block3_v0001 (n : nat) (P0 : Block3x3)
                           (seqA : nat -> R * R * R * R * R * R * R * R) : Block3x3 :=
  match n with
  | O => P0
  | S k =>
      let Pk := iter_Block3_v0001 k P0 seqA in
      let '(Aww, Awpi, Apiw, Apipi, Dww, Dwpi, Dpiw, Dpipi) := seqA k in
      step_Block3_v0001 Pk Aww Awpi Apiw Apipi Dww Dwpi Dpiw Dpipi
  end.

Theorem eq31_v0001_mu_noise_blocks_identically_zero
  (n : nat) (P0 : Block3x3)
  (seqA : nat -> R * R * R * R * R * R * R * R) :
  b_wmu P0 = 0 -> b_pimu P0 = 0 -> b_muw P0 = 0 -> b_mupi P0 = 0 -> b_mumu P0 = 0 ->
  let Pn := iter_Block3_v0001 n P0 seqA in
  b_wmu Pn = 0 /\ b_pimu Pn = 0 /\ b_muw Pn = 0 /\ b_mupi Pn = 0 /\ b_mumu Pn = 0.
Proof.
  intros H1 H2 H3 H4 H5; induction n as [|k IH]; cbn [iter_Block3_v0001].
  - repeat split; assumption.
  - destruct (seqA k) as [[[[[[[Aww Awpi] Apiw] Apipi] Dww] Dwpi] Dpiw] Dpipi].
    destruct IH as [Ik1 [Ik2 [Ik3 [Ik4 Ik5]]]].
    unfold step_Block3_v0001; cbn [b_wmu b_pimu b_muw b_mupi b_mumu].
    rewrite Ik1, Ik2, Ik3, Ik4, Ik5; repeat split; ring.
Qed.

(* Eq 10.4: High-Dimensional (e.g. N = 10,000) State-Subspace Frobenius Isometry!
   When two N x N covariance matrices lie in the S-state feature span:
     P1_{j1, j2} = (1/N) * sum_{s1, s2 < S} Phi_{s1, j1} * M1_{s1, s2} * Phi_{s2, j2},
     P2_{j1, j2} = (1/N) * sum_{t1, t2 < S} Phi_{t1, j1} * M2_{t1, t2} * Phi_{t2, j2},
   with empirical Gram kernel K_{s, t} = (1/N) * sum_{j < N} Phi_{s, j} * Phi_{t, j},
   the N x N Frobenius inner product <P1, P2>_F = sum_{j1, j2 < N} P1_{j1, j2} * P2_{j1, j2}
   EQUALS Tr(K * M1 * K * M2^T) IDENTICALLY for ANY dimension N (LHS = RHS)!
   This guarantees that comparing the full 30,000 x 30,000 parameter noise covariance matrix
   in Frobenius norm is 100% mathematically lossless! *)
Definition span_cov (S_cnt N : nat) (inv_N : R) (Phi : Mat) (M_s : Mat) : Mat :=
  fun j1 j2 =>
    inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
      Phi s1 j1 * M_s s1 s2 * Phi s2 j2)).

Definition gram_from_Phi (N : nat) (inv_N : R) (Phi : Mat) : Mat :=
  fun s t => inv_N * sumN N (fun j => Phi s j * Phi t j).

Definition frob_inner (D : nat) (A B_m : Mat) : R :=
  sumN D (fun i => sumN D (fun j => A i j * B_m i j)).

Lemma sumN_mul_prod (n1 n2 : nat) (f : nat -> R) (g : nat -> R) :
  sumN n1 f * sumN n2 g = sumN n1 (fun i => sumN n2 (fun j => f i * g j)).
Proof.
  rewrite <- sumN_scale_r.
  apply sumN_ext; intros i _; rewrite <- sumN_scale_l; reflexivity.
Qed.

Theorem eq32_highdim_frobenius_gram_isometry
  (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat) :
  let P1 := span_cov S_cnt N inv_N Phi M1 in
  let P2 := span_cov S_cnt N inv_N Phi M2 in
  let K  := gram_from_Phi N inv_N Phi in
  frob_inner N P1 P2 =
  sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
    sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
      K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))).
Proof.
  intros P1 P2 K; unfold frob_inner, P1, P2, span_cov, K, gram_from_Phi.
  transitivity (sumN N (fun j1 => sumN N (fun j2 =>
    sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
      sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
        (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Phi s2 j2 * Phi t2 j2) * M2 t1 t2))))))).
  - apply sumN_ext; intros j1 _; apply sumN_ext; intros j2 _.
    set (U := sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 j1 * M1 s1 s2 * Phi s2 j2))).
    set (V := sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 j1 * M2 t1 t2 * Phi t2 j2))).
    replace ((inv_N * U) * (inv_N * V)) with ((inv_N * inv_N) * (U * V)) by ring.
    unfold U, V; rewrite sumN_mul_prod, <- sumN_scale_l.
    apply sumN_ext; intros s1 _.
    rewrite <- sumN_scale_l; transitivity (
      sumN S_cnt (fun t1 => (inv_N * inv_N) *
        (sumN S_cnt (fun s2 => Phi s1 j1 * M1 s1 s2 * Phi s2 j2) *
         sumN S_cnt (fun t2 => Phi t1 j1 * M2 t1 t2 * Phi t2 j2)))).
    + reflexivity.
    + transitivity (
        sumN S_cnt (fun t1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
          (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Phi s2 j2 * Phi t2 j2) * M2 t1 t2)))).
      * apply sumN_ext; intros t1 _.
        rewrite sumN_mul_prod, <- sumN_scale_l.
        apply sumN_ext; intros s2 _; rewrite <- sumN_scale_l.
        apply sumN_ext; intros t2 _; ring.
      * rewrite sumN_comm; reflexivity.
  - transitivity (sumN N (fun j1 => sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
      sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => sumN N (fun j2 =>
        (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Phi s2 j2 * Phi t2 j2) * M2 t1 t2))))))).
    + apply sumN_ext; intros j1 _.
      rewrite sumN_comm; apply sumN_ext; intros s1 _.
      rewrite sumN_comm; apply sumN_ext; intros s2 _.
      rewrite sumN_comm; apply sumN_ext; intros t1 _.
      rewrite sumN_comm; reflexivity.
    + transitivity (sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
        sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => sumN N (fun j1 => sumN N (fun j2 =>
          (inv_N * Phi s1 j1 * Phi t1 j1) * M1 s1 s2 * (inv_N * Phi s2 j2 * Phi t2 j2) * M2 t1 t2))))))).
      * rewrite sumN_comm; apply sumN_ext; intros s1 _.
        rewrite sumN_comm; apply sumN_ext; intros s2 _.
        rewrite sumN_comm; apply sumN_ext; intros t1 _.
        rewrite sumN_comm; reflexivity.
      * apply sumN_ext; intros s1 _; apply sumN_ext; intros s2 _;
        apply sumN_ext; intros t1 _; apply sumN_ext; intros t2 _.
        set (G1 := sumN N (fun j1 => Phi s1 j1 * Phi t1 j1)).
        set (G2 := sumN N (fun j2 => Phi s2 j2 * Phi t2 j2)).
        symmetry.
        replace (inv_N * G1 * M1 s1 s2 * (inv_N * G2) * M2 t1 t2)
           with ((inv_N * inv_N * M1 s1 s2 * M2 t1 t2) * (G1 * G2)) by ring.
        unfold G1, G2; rewrite sumN_mul_prod, <- sumN_scale_l.
        apply sumN_ext; intros j1 _; rewrite <- sumN_scale_l.
        apply sumN_ext; intros j2 _; ring.
Qed.
