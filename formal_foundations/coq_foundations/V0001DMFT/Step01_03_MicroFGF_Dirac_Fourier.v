(* ========================================================================= *)
(* Step01_03_MicroFGF_Dirac_Fourier.v                                        *)
(* V0001 Re-Formulation: Step-by-Step Formal Verification of DMFT Stages 1-3 *)
(* Proves EVERY equation LHS = RHS in Stages 1, 2, and 3:                    *)
(*   Stage 1: 3-Sector (W, pi, mu) V0001 Microscopic Equations & FGF Z[J]    *)
(*   Stage 2: Dirac Constraint Embedding for Parameters & Local Fields       *)
(*   Stage 3: Fourier Response-Field Expansion & Feature Current Extraction  *)
(* Compatible with Coq 8.20.1 (0 Admitted, 0 Custom Axioms)                  *)
(* ========================================================================= *)

From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
Import ListNotations.
Open Scope R_scope.

(* ------------------------------------------------------------------------- *)
(* Section 0. Finite-Sum & Bilinear Inner-Product Algebra (Exact Equalities) *)
(* ------------------------------------------------------------------------- *)

Fixpoint sumN (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => sumN k f + f k
  end.

Lemma sumN_ext (n : nat) (f g : nat -> R) :
  (forall i, (i < n)%nat -> f i = g i) -> sumN n f = sumN n g.
Proof.
  induction n as [|n IH]; cbn; intro H; [reflexivity |].
  rewrite (IH (fun i Hi => H i ltac:(lia))), (H n ltac:(lia)).
  reflexivity.
Qed.

Lemma sumN_zero (n : nat) : sumN n (fun _ => 0) = 0.
Proof. induction n; cbn; lra. Qed.

Lemma sumN_plus (n : nat) (f g : nat -> R) :
  sumN n (fun i => f i + g i) = sumN n f + sumN n g.
Proof. induction n; cbn; [ring | rewrite IHn; ring]. Qed.

Lemma sumN_minus (n : nat) (f g : nat -> R) :
  sumN n (fun i => f i - g i) = sumN n f - sumN n g.
Proof. induction n; cbn; [ring | rewrite IHn; ring]. Qed.

Lemma sumN_opp (n : nat) (f : nat -> R) :
  sumN n (fun i => - f i) = - sumN n f.
Proof. induction n; cbn; [ring | rewrite IHn; ring]. Qed.

Lemma sumN_scale_l (n : nat) (c : R) (f : nat -> R) :
  sumN n (fun i => c * f i) = c * sumN n f.
Proof. induction n; cbn; [ring | rewrite IHn; ring]. Qed.

Lemma sumN_scale_r (n : nat) (c : R) (f : nat -> R) :
  sumN n (fun i => f i * c) = sumN n f * c.
Proof. induction n; cbn; [ring | rewrite IHn; ring]. Qed.

Lemma sumN_comm (n1 n2 : nat) (h : nat -> nat -> R) :
  sumN n1 (fun i => sumN n2 (fun j => h i j)) =
  sumN n2 (fun j => sumN n1 (fun i => h i j)).
Proof.
  induction n1 as [|m IHm]; cbn [sumN].
  - symmetry; apply sumN_zero.
  - rewrite IHm, <- sumN_plus; reflexivity.
Qed.

Definition Vec := nat -> R.

Definition dot (N : nat) (u v : Vec) : R :=
  sumN N (fun j => u j * v j).

Lemma dot_comm (N : nat) (u v : Vec) : dot N u v = dot N v u.
Proof. unfold dot; apply sumN_ext; intros; ring. Qed.

Lemma dot_zero_l (N : nat) (v : Vec) : dot N (fun _ => 0) v = 0.
Proof.
  unfold dot; transitivity (sumN N (fun _ => 0));
    [apply sumN_ext; intros; ring | apply sumN_zero].
Qed.

Lemma dot_zero_r (N : nat) (u : Vec) : dot N u (fun _ => 0) = 0.
Proof. rewrite dot_comm; apply dot_zero_l. Qed.

Lemma dot_add_l (N : nat) (u1 u2 v : Vec) :
  dot N (fun j => u1 j + u2 j) v = dot N u1 v + dot N u2 v.
Proof.
  unfold dot; rewrite <- sumN_plus; apply sumN_ext; intros; ring.
Qed.

Lemma dot_sub_l (N : nat) (u1 u2 v : Vec) :
  dot N (fun j => u1 j - u2 j) v = dot N u1 v - dot N u2 v.
Proof.
  unfold dot; rewrite <- sumN_minus; apply sumN_ext; intros; ring.
Qed.

Lemma dot_scale_l (N : nat) (c : R) (u v : Vec) :
  dot N (fun j => c * u j) v = c * dot N u v.
Proof.
  unfold dot; rewrite <- sumN_scale_l; apply sumN_ext; intros; ring.
Qed.

Lemma dot_add_r (N : nat) (u v1 v2 : Vec) :
  dot N u (fun j => v1 j + v2 j) = dot N u v1 + dot N u v2.
Proof.
  rewrite (dot_comm N u), dot_add_l, (dot_comm N v1), (dot_comm N v2); reflexivity.
Qed.

Lemma dot_scale_r (N : nat) (c : R) (u v : Vec) :
  dot N u (fun j => c * v j) = c * dot N u v.
Proof.
  rewrite (dot_comm N u), dot_scale_l, (dot_comm N v); reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 1. Stage 1: V0001 3-Sector (W, pi, mu) Microscopic Equations      *)
(* ------------------------------------------------------------------------- *)

Inductive Sector := SecW | SecPi | SecMu.

Record V0001Hyper := mkHyper {
  gamma_h  : R;
  eta_w_h  : R;
  eta_pi_h : R;
  eta_mu_h : R; (* Equal to 0 in V0001 (Behavior A: frozen mu) *)
  sig_pi_h : R;
  sig_mu_h : R;
  b_mu_h   : R
}.

(* Canonical V0001 Hyperparameters:
   gamma = 199/200 = 0.995, sig_pi = 4/5 = 0.8, sig_mu = 1, b_mu = 3/10 = 0.3,
   eta_mu = 0 (Behavior A: frozen behavior policy). *)
Definition V0001_canonical (eta_w eta_pi : R) : V0001Hyper := {|
  gamma_h  := 199 / 200;
  eta_w_h  := eta_w;
  eta_pi_h := eta_pi;
  eta_mu_h := 0;
  sig_pi_h := 4 / 5;
  sig_mu_h := 1;
  b_mu_h   := 3 / 10
|}.

Record Param3 := mkParam3 {
  p_w  : Vec;
  p_pi : Vec;
  p_mu : Vec
}.

Record TransitionSample := mkSample {
  s_cur  : nat;
  s_next : nat;
  xi_act : R;
  r_ext  : R
}.

(* Normalized 1D Gaussian density: N(x; m, sig^2) *)
Definition gauss_pdf (m sig x : R) : R :=
  / (sqrt (2 * PI) * sig) * exp (- ((x - m)^2) / (2 * sig^2)).

(* High-dimensional normalized projections (1 / sqrt(N) and 1 / sqrt(M)):
   V_w(s)  = (1 / sqrt(N)) * <w, phi(s)>
   m_pi(s) = (1 / sqrt(M)) * <theta^pi, psi(s)>
   m_mu(s) = b_mu + (1 / sqrt(M)) * <theta^mu, psi(s)> *)
Definition proj_V (N : nat) (phi : nat -> Vec) (w : Vec) (s : nat) : R :=
  / sqrt (INR N) * dot N w (phi s).

Definition proj_pi (M : nat) (psi : nat -> Vec) (th_pi : Vec) (s : nat) : R :=
  / sqrt (INR M) * dot M th_pi (psi s).

Definition proj_mu (M : nat) (b_mu : R) (psi : nat -> Vec) (th_mu : Vec) (s : nat) : R :=
  b_mu + / sqrt (INR M) * dot M th_mu (psi s).

(* Eq 1.1: Action generation a = m_mu + sig_mu * xi and policy gap tau = m_mu - m_pi
   give target action residual R = a - m_pi = tau + sig_mu * xi (LHS = RHS). *)
Theorem eq01_v0001_policy_gap_residual (m_pi m_mu sig_mu xi : R) :
  let a := m_mu + sig_mu * xi in
  let tau := m_mu - m_pi in
  a - m_pi = tau + sig_mu * xi.
Proof. intros; subst a tau; ring. Qed.

(* Importance ratio forms in V0001 / DMFT *)
Definition rho_from_densities (m_pi m_mu sig_pi sig_mu a : R) : R :=
  gauss_pdf m_pi sig_pi a / gauss_pdf m_mu sig_mu a.

Definition rho_compact_R (sig_pi sig_mu tau xi : R) : R :=
  (sig_mu / sig_pi) *
  exp (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2).

Definition rho_expanded_tau_xi (sig_pi sig_mu tau xi : R) : R :=
  (sig_mu / sig_pi) *
  exp (- (tau^2) / (2 * sig_pi^2)
       - (sig_mu * tau * xi) / (sig_pi^2)
       + (1 / 2) * (1 - (sig_mu^2) / (sig_pi^2)) * (xi^2)).

(* Eq 1.2: Exact equality (LHS = RHS) of all three importance ratio expressions:
   (1) Ratio of Gaussian policy densities pi(a|s) / mu(a|s)
   (2) Compact (tau, xi) residual form in DMFT.tex Eq.(2)
   (3) Fully expanded quadratic exponent in DMFT_Expanded_Six_and_Eight_Relations.tex Eq.(3) *)
Theorem eq02_v0001_gaussian_importance_ratio (m_pi m_mu sig_pi sig_mu xi : R) :
  0 < sig_pi -> 0 < sig_mu ->
  let a := m_mu + sig_mu * xi in
  let tau := m_mu - m_pi in
  rho_from_densities m_pi m_mu sig_pi sig_mu a = rho_compact_R sig_pi sig_mu tau xi /\
  rho_compact_R sig_pi sig_mu tau xi = rho_expanded_tau_xi sig_pi sig_mu tau xi.
Proof.
  intros Hspi Hsmu; cbv zeta.
  assert (H2pi : 0 < sqrt (2 * PI)) by (apply sqrt_lt_R0; pose proof PI_RGT_0; lra).
  assert (Hexp1 :
    - (((m_mu + sig_mu * xi - m_pi)^2) / (2 * sig_pi^2)) -
    (- (((m_mu + sig_mu * xi - m_mu)^2) / (2 * sig_mu^2))) =
    - (((m_mu - m_pi + sig_mu * xi)^2) / (2 * sig_pi^2)) + (xi^2) / 2).
  { field; split; lra. }
  assert (Hexp2 :
    - (((m_mu - m_pi) + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2 =
    - ((m_mu - m_pi)^2) / (2 * sig_pi^2)
    - (sig_mu * (m_mu - m_pi) * xi) / (sig_pi^2)
    + (1 / 2) * (1 - (sig_mu^2) / (sig_pi^2)) * (xi^2)).
  { field; lra. }
  split.
  - unfold rho_from_densities, gauss_pdf, rho_compact_R.
    set (e1 := - ((m_mu + sig_mu * xi - m_pi)^2) / (2 * sig_pi^2)).
    set (e2 := - ((m_mu + sig_mu * xi - m_mu)^2) / (2 * sig_mu^2)).
    assert (Hpos_e2 : 0 < exp e2) by apply exp_pos.
    replace ((/ (sqrt (2 * PI) * sig_pi) * exp e1) / (/ (sqrt (2 * PI) * sig_mu) * exp e2))
       with ((sig_mu / sig_pi) * (exp e1 * / exp e2))
      by (field; repeat split; lra).
    rewrite <- exp_Ropp, <- exp_plus.
    f_equal; f_equal; unfold e1, e2; lra.
  - unfold rho_compact_R, rho_expanded_tau_xi.
    f_equal; f_equal; field; lra.
Qed.

(* Eq 1.3: Exact TD(0) residual decomposition (LHS = RHS) for both external reward r_ext
   and linear reward teacher r_s = (1/sqrt(N)) <w_R, phi(s)> *)
Theorem eq03_v0001_td_residual_decomp (N : nat) (gamma : R)
                                      (phi : nat -> Vec) (w w_R : Vec)
                                      (s s_next : nat) :
  0 < INR N ->
  let r_s := proj_V N phi w_R s in
  r_s + gamma * proj_V N phi w s_next - proj_V N phi w s =
  / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)).
Proof.
  intros HN; cbv zeta; unfold proj_V.
  rewrite dot_sub_l; ring.
Qed.

(* Scalar forces of the 3-sector system:
   F^w  = rho * Delta
   F^pi = rho * Delta * R / sig_pi^2
   F^mu = mu_drive (equals 0 for V0001 Behavior A!) *)
Definition force_w (rho Delta : R) : R := rho * Delta.
Definition force_pi (sig_pi rho Delta R_act : R) : R := rho * Delta * R_act / (sig_pi^2).
Definition force_mu_v0001 : R := 0.

(* Batch-B, High-Dim-(N, M) microscopic update step for general 3-sector AC vs V0001 *)
Definition micro_step_3sec (h : V0001Hyper) (N M B : nat)
                           (phi psi : nat -> Vec)
                           (X : Param3) (batch : nat -> TransitionSample)
                           (mu_signal : nat -> R) : Param3 :=
  let scale_w  := eta_w_h h  / (INR B * sqrt (INR N)) in
  let scale_pi := eta_pi_h h / (INR B * sqrt (INR M)) in
  let scale_mu := eta_mu_h h / (INR B * sqrt (INR M)) in
  {|
    p_w := fun j =>
      p_w X j + scale_w * sumN B (fun b =>
        let e := batch b in
        let m_p := proj_pi M psi (p_pi X) (s_cur e) in
        let m_m := proj_mu M (b_mu_h h) psi (p_mu X) (s_cur e) in
        let tau := m_m - m_p in
        let R_a := tau + sig_mu_h h * xi_act e in
        let rho := rho_compact_R (sig_pi_h h) (sig_mu_h h) tau (xi_act e) in
        let del := r_ext e + gamma_h h * proj_V N phi (p_w X) (s_next e)
                           - proj_V N phi (p_w X) (s_cur e) in
        force_w rho del * phi (s_cur e) j);
    p_pi := fun j =>
      p_pi X j + scale_pi * sumN B (fun b =>
        let e := batch b in
        let m_p := proj_pi M psi (p_pi X) (s_cur e) in
        let m_m := proj_mu M (b_mu_h h) psi (p_mu X) (s_cur e) in
        let tau := m_m - m_p in
        let R_a := tau + sig_mu_h h * xi_act e in
        let rho := rho_compact_R (sig_pi_h h) (sig_mu_h h) tau (xi_act e) in
        let del := r_ext e + gamma_h h * proj_V N phi (p_w X) (s_next e)
                           - proj_V N phi (p_w X) (s_cur e) in
        force_pi (sig_pi_h h) rho del R_a * psi (s_cur e) j);
    p_mu := fun j =>
      p_mu X j + scale_mu * sumN B (fun b =>
        let e := batch b in
        mu_signal b * psi (s_cur e) j)
  |}.

(* Eq 1.4: In V0001 (Behavior A: eta_mu = 0), the behavior parameter sector p_mu is
   strictly invariant (p_mu_{n+1} = p_mu_n) and independent of any behavior signal! *)
Theorem eq04_v0001_behavior_sector_frozen (eta_w eta_pi : R) (N M B : nat)
                                          (phi psi : nat -> Vec)
                                          (X : Param3) (batch : nat -> TransitionSample)
                                          (sig1 sig2 : nat -> R) :
  let h := V0001_canonical eta_w eta_pi in
  micro_step_3sec h N M B phi psi X batch sig1 =
  micro_step_3sec h N M B phi psi X batch sig2 /\
  p_mu (micro_step_3sec h N M B phi psi X batch sig1) = p_mu X.
Proof.
  cbv zeta; unfold micro_step_3sec, V0001_canonical; cbn [eta_mu_h p_mu].
  split.
  - f_equal; apply functional_extensionality; intro j.
    unfold Rdiv; ring.
  - apply functional_extensionality; intro j.
    unfold Rdiv; ring.
Qed.

(* Stage 1 Generating Functional Z[J] in Real/Imaginary Pair Form (exp(i * Phase)) *)
Record ComplexVal := mkC { re_part : R; im_part : R }.

Definition exp_i (phase : R) : ComplexVal := mkC (cos phase) (sin phase).

Definition source_phase_step (N M : nat) (Jw Jpi Jmu : Param3 -> R) (X : Param3) : R :=
  Jw X + Jpi X + Jmu X.

Definition path_source_phase (L N M : nat) (J : nat -> Param3) (X_path : nat -> Param3) : R :=
  sumN (S L) (fun n =>
    dot N (p_w (J n)) (p_w (X_path n)) +
    dot M (p_pi (J n)) (p_pi (X_path n)) +
    dot M (p_mu (J n)) (p_mu (X_path n))).

(* Normalized linear expectation operator interface *)
Record NormExpectation (Omega : Type) := mkNormExp {
  E_val   : (Omega -> R) -> R;
  E_ext   : forall f g, (forall w, f w = g w) -> E_val f = E_val g;
  E_const : forall c, E_val (fun _ => c) = c;
  E_lin   : forall a b f g, E_val (fun w => a * f w + b * g w) = a * E_val f + b * E_val g
}.

Definition FGF_Z {Omega : Type} (E : NormExpectation Omega)
                 (L N M : nat) (X_traj : Omega -> nat -> Param3)
                 (J : nat -> Param3) : ComplexVal :=
  mkC (E_val Omega E (fun w => cos (path_source_phase L N M J (X_traj w))))
      (E_val Omega E (fun w => sin (path_source_phase L N M J (X_traj w)))).

Definition zero_sources : nat -> Param3 :=
  fun _ => {| p_w := fun _ => 0; p_pi := fun _ => 0; p_mu := fun _ => 0 |}.

(* Eq 1.5: Exact Normalization of the Field Generating Functional Z[0] = (1, 0) (LHS = RHS) *)
Theorem eq05_fgf_zero_source_normalization {Omega : Type} (E : NormExpectation Omega)
                                           (L N M : nat) (X_traj : Omega -> nat -> Param3) :
  FGF_Z E L N M X_traj zero_sources = mkC 1 0.
Proof.
  unfold FGF_Z.
  assert (Hphase0 : forall w, path_source_phase L N M zero_sources (X_traj w) = 0).
  { intro w; unfold path_source_phase, zero_sources; cbn [p_w p_pi p_mu].
    transitivity (sumN (S L) (fun _ => 0)).
    - apply sumN_ext; intros n _; rewrite !dot_zero_l; ring.
    - apply sumN_zero. }
  f_equal.
  - transitivity (E_val Omega E (fun _ => 1)).
    + apply E_ext; intro w; rewrite Hphase0, cos_0; reflexivity.
    + apply E_const.
  - transitivity (E_val Omega E (fun _ => 0)).
    + apply E_ext; intro w; rewrite Hphase0, sin_0; reflexivity.
    + apply E_const.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 2. Stage 2 & Stage 3: Dirac Constraint Embedding & Fourier Split  *)
(* ------------------------------------------------------------------------- *)

(* Abstract Dirac constraint elimination:
   Integrating out an auxiliary variable y constrained by delta(y - target)
   evaluates any integrand G(y) at G(target) (LHS = RHS). *)
Definition dirac_eval {Y : Type} (target : Y) (G : Y -> R) : R := G target.

Theorem eq06_dirac_embedding_elimination {Y1 Y2 : Type}
                                         (t1 : Y1) (t2 : Y1 -> Y2)
                                         (G : Y1 -> Y2 -> R) :
  dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
  G t1 (t2 t1).
Proof. reflexivity. Qed.

(* Stage 3: Full Fourier Action S_total BEFORE Rearrangement vs AFTER Rearrangement
   At outer iteration n, we have:
   - Parameter trajectory X_n = (w_n, th_pi_n, th_mu_n) and X_{n+1}
   - Parameter response fields Xhat_n = (what_n, thhat_pi_n, thhat_mu_n)
   - Auxiliary trajectory fields (Delta_{n,b}, tau_{n,b}) and responses (Dhat_{n,b}, tauhat_{n,b})
   - Scalar forces (Fw_{n,b}, Fpi_{n,b}, Fmu_{n,b}) with prefactors (cw, cpi, cmu)
   Let us write the EXACT un-rearranged Fourier phase S_fourier_LHS (from directly
   replacing every Dirac delta by its Fourier response field) and prove LHS = RHS
   with S_kin_src + S_feature_linear! *)

Record AuxFieldsB := mkAuxB {
  Del_b    : nat -> R;
  tau_b    : nat -> R;
  Delhat_b : nat -> R;
  tauhat_b : nat -> R;
  Fw_b     : nat -> R;
  Fpi_b    : nat -> R;
  Fmu_b    : nat -> R
}.

(* Direct Dirac-to-Fourier substitution at outer step n (LHS of Stage 3): *)
Definition S_fourier_step_LHS (N M B : nat) (gamma b_mu cw cpi cmu : R)
                              (phi psi : nat -> Vec) (w_R : Vec)
                              (Xn Xnext Xhat J_n : Param3)
                              (aux : AuxFieldsB) (s_of s_next_of : nat -> nat) : R :=
  (* External source terms at step n *)
  (dot N (p_w J_n) (p_w Xn) + dot M (p_pi J_n) (p_pi Xn) + dot M (p_mu J_n) (p_mu Xn))
  (* Parameter update Dirac-Fourier terms: hat_X^T (X_{n+1} - X_n - sum_b c * F * feat) *)
  + dot N (p_w Xhat)
      (fun j => p_w Xnext j - p_w Xn j - cw * sumN B (fun b => Fw_b aux b * phi (s_of b) j))
  + dot M (p_pi Xhat)
      (fun j => p_pi Xnext j - p_pi Xn j - cpi * sumN B (fun b => Fpi_b aux b * psi (s_of b) j))
  + dot M (p_mu Xhat)
      (fun j => p_mu Xnext j - p_mu Xn j - cmu * sumN B (fun b => Fmu_b aux b * psi (s_of b) j))
  (* Local field Dirac-Fourier terms for Delta_{n,b} and tau_{n,b} *)
  + sumN B (fun b =>
      Delhat_b aux b *
        (Del_b aux b - (/ sqrt (INR N) * dot N (fun j => w_R j - p_w Xn j) (phi (s_of b))
                        + gamma * (/ sqrt (INR N) * dot N (p_w Xn) (phi (s_next_of b)))))
      + tauhat_b aux b *
        (tau_b aux b - (b_mu + / sqrt (INR M) * dot M (p_mu Xn) (psi (s_of b))
                        - / sqrt (INR M) * dot M (p_pi Xn) (psi (s_of b))))).

(* Separated Kinematic+Source+Auxiliary Part (independent of random features phi, psi): *)
Definition S_kin_src_aux_step (N M B : nat) (b_mu : R)
                              (Xn Xnext Xhat J_n : Param3)
                              (aux : AuxFieldsB) : R :=
  (dot N (p_w J_n) (p_w Xn) + dot M (p_pi J_n) (p_pi Xn) + dot M (p_mu J_n) (p_mu Xn))
  + dot N (p_w Xhat) (fun j => p_w Xnext j - p_w Xn j)
  + dot M (p_pi Xhat) (fun j => p_pi Xnext j - p_pi Xn j)
  + dot M (p_mu Xhat) (fun j => p_mu Xnext j - p_mu Xn j)
  + sumN B (fun b =>
      Delhat_b aux b * Del_b aux b + tauhat_b aux b * (tau_b aux b - b_mu)).

(* Extracted Linear Feature Currents F_phi(b), F_phi_next(b), F_psi(b) (matching DMFT.tex Eq.11-16): *)
Definition curr_phi (N : nat) (cw : R) (w_R : Vec) (Xn Xhat : Param3)
                    (aux : AuxFieldsB) (b : nat) : Vec :=
  fun j =>
    - cw * Fw_b aux b * p_w Xhat j
    - (/ sqrt (INR N)) * Delhat_b aux b * (w_R j - p_w Xn j).

Definition curr_phi_next (N : nat) (gamma : R) (Xn : Param3)
                         (aux : AuxFieldsB) (b : nat) : Vec :=
  fun j =>
    - (gamma * / sqrt (INR N)) * Delhat_b aux b * p_w Xn j.

Definition curr_psi (M : nat) (cpi cmu : R) (Xn Xhat : Param3)
                    (aux : AuxFieldsB) (b : nat) : Vec :=
  fun j =>
    - cpi * Fpi_b aux b * p_pi Xhat j
    - cmu * Fmu_b aux b * p_mu Xhat j
    - (/ sqrt (INR M)) * tauhat_b aux b * (p_mu Xn j - p_pi Xn j).

Definition S_feature_linear_step (N M B : nat) (gamma cw cpi cmu : R)
                                 (phi psi : nat -> Vec) (w_R : Vec)
                                 (Xn Xhat : Param3) (aux : AuxFieldsB)
                                 (s_of s_next_of : nat -> nat) : R :=
  sumN B (fun b =>
    dot N (curr_phi N cw w_R Xn Xhat aux b) (phi (s_of b)) +
    dot N (curr_phi_next N gamma Xn aux b) (phi (s_next_of b)) +
    dot M (curr_psi M cpi cmu Xn Xhat aux b) (psi (s_of b))).

(* Helper lemma: swapping dot product with finite batch sum sumN B *)
Lemma dot_sumN_swap (D B : nat) (c : R) (u : Vec) (coef : nat -> R) (feat : nat -> Vec) :
  dot D u (fun j => c * sumN B (fun b => coef b * feat b j)) =
  sumN B (fun b => dot D (fun j => c * coef b * u j) (feat b)).
Proof.
  unfold dot.
  transitivity (sumN D (fun j => sumN B (fun b => (c * coef b * u j) * feat b j))).
  - apply sumN_ext; intros j _.
    rewrite <- sumN_scale_l, <- sumN_scale_l.
    apply sumN_ext; intros b _; ring.
  - apply sumN_comm.
Qed.

(* Eq 3.1 (Master Stage 2 -> Stage 3 Rearrangement Theorem):
   Exact equality (LHS = RHS) decomposing the full Dirac-Fourier phase at each
   outer iteration n into the feature-free kinematic/source/auxiliary action
   PLUS the linear feature-coupling action S_feature_linear_step! *)
Theorem eq07_fourier_exponent_kin_constr_upd_split
  (N M B : nat) (gamma b_mu cw cpi cmu : R)
  (phi psi : nat -> Vec) (w_R : Vec)
  (Xn Xnext Xhat J_n : Param3)
  (aux : AuxFieldsB) (s_of s_next_of : nat -> nat) :
  S_fourier_step_LHS N M B gamma b_mu cw cpi cmu phi psi w_R Xn Xnext Xhat J_n aux s_of s_next_of =
  S_kin_src_aux_step N M B b_mu Xn Xnext Xhat J_n aux +
  S_feature_linear_step N M B gamma cw cpi cmu phi psi w_R Xn Xhat aux s_of s_next_of.
Proof.
  unfold S_fourier_step_LHS, S_kin_src_aux_step, S_feature_linear_step.
  replace (fun j : nat => p_w Xnext j - p_w Xn j - cw * sumN B (fun b : nat => Fw_b aux b * phi (s_of b) j))
     with (fun j : nat => (p_w Xnext j - p_w Xn j) + ((- cw) * sumN B (fun b : nat => Fw_b aux b * phi (s_of b) j)))
    by (apply functional_extensionality; intro; ring).
  replace (fun j : nat => p_pi Xnext j - p_pi Xn j - cpi * sumN B (fun b : nat => Fpi_b aux b * psi (s_of b) j))
     with (fun j : nat => (p_pi Xnext j - p_pi Xn j) + ((- cpi) * sumN B (fun b : nat => Fpi_b aux b * psi (s_of b) j)))
    by (apply functional_extensionality; intro; ring).
  replace (fun j : nat => p_mu Xnext j - p_mu Xn j - cmu * sumN B (fun b : nat => Fmu_b aux b * psi (s_of b) j))
     with (fun j : nat => (p_mu Xnext j - p_mu Xn j) + ((- cmu) * sumN B (fun b : nat => Fmu_b aux b * psi (s_of b) j)))
    by (apply functional_extensionality; intro; ring).
  rewrite !dot_add_r.
  rewrite (dot_sumN_swap N B (- cw) (p_w Xhat) (Fw_b aux) (fun b => phi (s_of b))).
  rewrite (dot_sumN_swap M B (- cpi) (p_pi Xhat) (Fpi_b aux) (fun b => psi (s_of b))).
  rewrite (dot_sumN_swap M B (- cmu) (p_mu Xhat) (Fmu_b aux) (fun b => psi (s_of b))).
  set (src := dot N (p_w J_n) (p_w Xn) + dot M (p_pi J_n) (p_pi Xn) + dot M (p_mu J_n) (p_mu Xn)).
  set (kw := dot N (p_w Xhat) (fun j : nat => p_w Xnext j - p_w Xn j)).
  set (kpi := dot M (p_pi Xhat) (fun j : nat => p_pi Xnext j - p_pi Xn j)).
  set (kmu := dot M (p_mu Xhat) (fun j : nat => p_mu Xnext j - p_mu Xn j)).
  assert (Hbatch :
    sumN B (fun b => dot N (fun j => - cw * Fw_b aux b * p_w Xhat j) (phi (s_of b)))
    + sumN B (fun b => dot M (fun j => - cpi * Fpi_b aux b * p_pi Xhat j) (psi (s_of b)))
    + sumN B (fun b => dot M (fun j => - cmu * Fmu_b aux b * p_mu Xhat j) (psi (s_of b)))
    + sumN B (fun b =>
        Delhat_b aux b *
          (Del_b aux b - (/ sqrt (INR N) * dot N (fun j => w_R j - p_w Xn j) (phi (s_of b))
                          + gamma * (/ sqrt (INR N) * dot N (p_w Xn) (phi (s_next_of b)))))
        + tauhat_b aux b *
          (tau_b aux b - (b_mu + / sqrt (INR M) * dot M (p_mu Xn) (psi (s_of b))
                          - / sqrt (INR M) * dot M (p_pi Xn) (psi (s_of b))))) =
    sumN B (fun b =>
      Delhat_b aux b * Del_b aux b + tauhat_b aux b * (tau_b aux b - b_mu)) +
    sumN B (fun b =>
      dot N (curr_phi N cw w_R Xn Xhat aux b) (phi (s_of b)) +
      dot N (curr_phi_next N gamma Xn aux b) (phi (s_next_of b)) +
      dot M (curr_psi M cpi cmu Xn Xhat aux b) (psi (s_of b)))).
  { rewrite <- !sumN_plus.
    apply sumN_ext; intros b _.
    unfold curr_phi, curr_phi_next, curr_psi.
    replace (fun j : nat => - cw * Fw_b aux b * p_w Xhat j - / sqrt (INR N) * Delhat_b aux b * (w_R j - p_w Xn j))
       with (fun j : nat => (- (cw * Fw_b aux b)) * p_w Xhat j + (- (/ sqrt (INR N) * Delhat_b aux b)) * (w_R j - p_w Xn j))
      by (apply functional_extensionality; intro; ring).
    replace (fun j : nat => - (gamma * / sqrt (INR N)) * Delhat_b aux b * p_w Xn j)
       with (fun j : nat => (- (gamma * / sqrt (INR N) * Delhat_b aux b)) * p_w Xn j)
      by (apply functional_extensionality; intro; ring).
    replace (fun j : nat => - cpi * Fpi_b aux b * p_pi Xhat j - cmu * Fmu_b aux b * p_mu Xhat j - / sqrt (INR M) * tauhat_b aux b * (p_mu Xn j - p_pi Xn j))
       with (fun j : nat => ((- (cpi * Fpi_b aux b)) * p_pi Xhat j + (- (cmu * Fmu_b aux b)) * p_mu Xhat j) + (- (/ sqrt (INR M) * tauhat_b aux b)) * (p_mu Xn j - p_pi Xn j))
      by (apply functional_extensionality; intro; ring).
    replace (fun j : nat => - cw * Fw_b aux b * p_w Xhat j)
       with (fun j : nat => (- (cw * Fw_b aux b)) * p_w Xhat j)
      by (apply functional_extensionality; intro; ring).
    replace (fun j : nat => - cpi * Fpi_b aux b * p_pi Xhat j)
       with (fun j : nat => (- (cpi * Fpi_b aux b)) * p_pi Xhat j)
      by (apply functional_extensionality; intro; ring).
    replace (fun j : nat => - cmu * Fmu_b aux b * p_mu Xhat j)
       with (fun j : nat => (- (cmu * Fmu_b aux b)) * p_mu Xhat j)
      by (apply functional_extensionality; intro; ring).
    rewrite !dot_add_l, !dot_scale_l, !dot_sub_l; ring. }
  lra.
Qed.

(* Eq 3.2: Multi-step Outer-Iteration Action Equality (summing n = 0 .. L-1):
   sum_{n=0}^{L-1} S_fourier_step_LHS(n) =
   sum_{n=0}^{L-1} S_kin_src_aux_step(n) + sum_{n=0}^{L-1} S_feature_linear_step(n) *)
Theorem eq07b_multi_iteration_fourier_split
  (L N M B : nat) (gamma b_mu cw cpi cmu : R)
  (phi psi : nat -> nat -> Vec) (w_R : Vec)
  (X_path Xhat_path J_path : nat -> Param3)
  (aux_path : nat -> AuxFieldsB) (s_of s_next_of : nat -> nat -> nat) :
  sumN L (fun n =>
    S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
      (phi n) (psi n) w_R (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
      (aux_path n) (s_of n) (s_next_of n)) =
  sumN L (fun n =>
    S_kin_src_aux_step N M B b_mu (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)) +
  sumN L (fun n =>
    S_feature_linear_step N M B gamma cw cpi cmu
      (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)).
Proof.
  rewrite <- sumN_plus.
  apply sumN_ext; intros n _.
  apply eq07_fourier_exponent_kin_constr_upd_split.
Qed.
