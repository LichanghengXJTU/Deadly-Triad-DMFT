From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition step01_v0263_gauss_kernel (sig m a : R) : R :=
  (1 / sig) * exp (- ((a - m) ^ 2 / (2 * sig ^ 2))).

Definition step01_v0263_rho_D (sig_pi sig_mu m_pi m_mu a : R) : R :=
  (sig_mu / sig_pi) *
    exp (- ((a - m_pi) ^ 2 / (2 * sig_pi ^ 2))
         + (((a - m_pi) - (m_mu - m_pi)) ^ 2 / (2 * sig_mu ^ 2))).

Definition step01_v0263_zero_param4 : Param4 :=
  mkParam4 (fun _ : nat => 0) (fun _ : nat => 0)
           (fun _ : nat => 0) (fun _ : nat => 0).

Definition step01_v0263_source_exp4 (N M D4 : nat) (J X : Param4) : R :=
  dot N (p4_w J) (p4_w X)
  + dot M (p4_pi J) (p4_pi X)
  + dot M (p4_mu J) (p4_mu X)
  + dot D4 (p4_aux J) (p4_aux X).

Definition step01_v0263_source_factor4 (N M D4 : nat) (J X : Param4) : R :=
  exp (step01_v0263_source_exp4 N M D4 J X).

Lemma step01_v0263_dot_zero_l :
  forall (n : nat) (v : Vec), dot n (fun _ : nat => 0) v = 0.
Proof.
  intros n v.
  unfold dot.
  assert (H : sumN n (fun j : nat => (fun _ : nat => 0) j * v j)
              = sumN n (fun _ : nat => 0)).
  { apply sumN_ext.
    intros i Hi.
    change (0 * v i = 0).
    apply Rmult_0_l. }
  rewrite H.
  apply sumN_zero.
Qed.

Lemma step01_v0263_source_factor4_zero :
  forall (N M D4 : nat) (X : Param4),
    step01_v0263_source_factor4 N M D4
      step01_v0263_zero_param4 X = 1.
Proof.
  intros N M D4 X.
  unfold step01_v0263_source_factor4, step01_v0263_source_exp4,
         step01_v0263_zero_param4.
  change (exp (dot N (fun _ : nat => 0) (p4_w X)
             + dot M (fun _ : nat => 0) (p4_pi X)
             + dot M (fun _ : nat => 0) (p4_mu X)
             + dot D4 (fun _ : nat => 0) (p4_aux X)) = 1).
  repeat rewrite step01_v0263_dot_zero_l.
  replace (0 + 0 + 0 + 0) with 0 by ring.
  apply exp_0.
Qed.

Lemma step01_v0263_exp_mul_neg :
  forall b : R, exp b * exp (- b) = 1.
Proof.
  intros b.
  rewrite <- exp_plus.
  replace (b + - b) with 0 by ring.
  apply exp_0.
Qed.

Lemma step01_v0263_exp_neg_eq_inv :
  forall b : R, exp (- b) = / exp b.
Proof.
  intros b.
  assert (Hb : exp b <> 0) by (apply Rgt_not_eq; apply exp_pos).
  assert (Hvw : exp b * exp (- b) = 1)
    by apply step01_v0263_exp_mul_neg.
  assert (Hvw' : exp (- b) * exp b = 1).
  { rewrite Rmult_comm. exact Hvw. }
  assert (Hinv_exp : exp b * (/ exp b) = 1).
  { apply Rinv_r. exact Hb. }
  transitivity ((exp (- b) * exp b) * (/ exp b)).
  - symmetry.
    rewrite Rmult_assoc.
    rewrite Hinv_exp.
    ring.
  - rewrite Hvw'.
    ring.
Qed.

Lemma step01_v0263_div_eq_from_mul :
  forall x y z : R, y <> 0 -> x = z * y -> x / y = z.
Proof.
  intros x y z Hy H.
  assert (Hyy : y * (/ y) = 1) by (apply Rinv_r; exact Hy).
  rewrite H.
  unfold Rdiv.
  rewrite Rmult_assoc.
  rewrite Hyy.
  ring.
Qed.

Theorem Step01_prior :
  forall (Omega : Type) (E : NormExpectation Omega),
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    forall (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
      (S_cnt : nat) (p_cur : Vec) (P_mu : Mat),
      (forall s : nat, (s < S_cnt)%nat ->
         sumN S_cnt (fun sp => P_mu s sp) = 1) ->
      FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0
      /\ sumN S_cnt (fun sp =>
            sumN S_cnt (fun s => p_cur s * P_mu s sp))
         = sumN S_cnt p_cur
      /\ (forall n : nat,
            E_val Omega E
              (fun w : Omega =>
                 step01_v0263_source_factor4 N M D4
                   step01_v0263_zero_param4 (X_traj w n)) = 1)
      /\ (forall (sig_pi sig_mu m_pi m_mu a : R),
            0 < sig_pi -> 0 < sig_mu ->
            step01_v0263_gauss_kernel sig_pi m_pi a /
              step01_v0263_gauss_kernel sig_mu m_mu a =
            step01_v0263_rho_D sig_pi sig_mu m_pi m_mu a).
Proof.
  intros Omega E HE L N M D4 X_traj S_cnt p_cur P_mu Hrow.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq40_fgf4_zero_source_normalization
             Omega E L N M D4 X_traj).
  - exact (v0032_eq00_markov_marginal_mass_conservation
             S_cnt p_cur P_mu Hrow).
  - intros n.
    transitivity (E_val Omega E (fun _ : Omega => 1)).
    + apply (E_ext Omega E).
      intros w.
      exact (step01_v0263_source_factor4_zero
               N M D4 (X_traj w n)).
    + exact HE.
  - intros sig_pi sig_mu m_pi m_mu a Hspi Hsm.
    unfold step01_v0263_gauss_kernel, step01_v0263_rho_D.
    replace (a - m_mu)
      with ((a - m_pi) - (m_mu - m_pi)) by ring.
    set (A := ((a - m_pi) ^ 2 / (2 * sig_pi ^ 2))).
    set (B := (((a - m_pi) - (m_mu - m_pi)) ^ 2
               / (2 * sig_mu ^ 2))).
    rewrite exp_plus.
    rewrite (step01_v0263_exp_neg_eq_inv B).
    set (w := exp B).
    set (u := exp (- A)).
    assert (Hsm_nz : sig_mu <> 0) by (apply Rgt_not_eq; exact Hsm).
    assert (Hw_pos : 0 < w) by (unfold w; apply exp_pos).
    assert (Hw_nz : w <> 0) by (apply Rgt_not_eq; exact Hw_pos).
    apply (step01_v0263_div_eq_from_mul
             ((1 / sig_pi) * u)
             ((1 / sig_mu) * (/ w))
             ((sig_mu / sig_pi) * (u * w))).
    + assert (Hinv_sm_pos : 0 < / sig_mu)
        by (apply Rinv_0_lt_compat; exact Hsm).
      assert (Hone_sm_pos : 0 < 1 / sig_mu).
      { unfold Rdiv. rewrite Rmult_1_l. exact Hinv_sm_pos. }
      assert (Hinv_w_pos : 0 < / w)
        by (apply Rinv_0_lt_compat; exact Hw_pos).
      apply Rgt_not_eq.
      apply Rmult_lt_0_compat; assumption.
    + assert (Hsm_mul : sig_mu * (/ sig_mu) = 1).
      { apply Rinv_r. exact Hsm_nz. }
      assert (Hw_mul : w * (/ w) = 1).
      { apply Rinv_r. exact Hw_nz. }
      unfold Rdiv.
      assert (Hrearr :
        ((sig_mu * (/ sig_pi)) * (u * w)) * ((1 * (/ sig_mu)) * (/ w))
        = ((sig_mu * (/ sig_mu)) * (w * (/ w))) * (u * (/ sig_pi)))
        by ring.
      rewrite Hrearr.
      rewrite Hsm_mul.
      rewrite Hw_mul.
      ring.
Qed.

(* The original path and exponent identities and the actual Gaussian density quotient. *)
Theorem v0263_ngq_step01_markov_trace_fgf :
  (forall (Omega : Type) (E : NormExpectation Omega),
    E_val Omega E (fun _ : Omega => 1) = 1 ->
    forall (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
      (S_cnt : nat) (p_cur : Vec) (P_mu : Mat),
      (forall s : nat, (s < S_cnt)%nat ->
         sumN S_cnt (fun sp => P_mu s sp) = 1) ->
      FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0
      /\ sumN S_cnt (fun sp =>
            sumN S_cnt (fun s => p_cur s * P_mu s sp))
         = sumN S_cnt p_cur
      /\ (forall n : nat,
            E_val Omega E
              (fun w : Omega =>
                 step01_v0263_source_factor4 N M D4
                   step01_v0263_zero_param4 (X_traj w n)) = 1)
      /\ (forall (sig_pi sig_mu m_pi m_mu a : R),
            0 < sig_pi -> 0 < sig_mu ->
            step01_v0263_gauss_kernel sig_pi m_pi a /
              step01_v0263_gauss_kernel sig_mu m_mu a =
            step01_v0263_rho_D sig_pi sig_mu m_pi m_mu a)) /\
  (forall (mPi mMu sPi sMu xi : R), 0 < sPi -> 0 < sMu ->
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi /\
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi).
Proof.
  split.
  - exact (@Step01_prior).
  - intros mPi mMu sPi sMu xi hPi hMu.
    exact (eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu).
Qed.
