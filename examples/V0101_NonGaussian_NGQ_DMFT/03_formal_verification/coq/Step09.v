From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Fixpoint step09_prod (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 1
  | S k => step09_prod k f * f k
  end.

Fixpoint step09_pow (x : R) (n : nat) : R :=
  match n with
  | O => 1
  | S k => x * step09_pow x k
  end.

Theorem v0101_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 : R),
  0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
  forall (Q : nat) (a : nat -> R),
  let C := 1 / (1 - eps) in
  (sumN Q (fun i : nat =>
      mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a i) *
      (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)) ^ 2)
    <= C * sumN Q (fun i : nat => gauss_pdf m_pi sig_pi (a i))) /\
  (1 / (1 - (1 / 4)) = 4 / 3) /\
  (forall (B : nat) (a2 : nat -> R),
      step09_prod B (fun i : nat =>
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a2 i)) ^ 2)
      <= step09_pow (C * C) B) /\
  (forall a0 : R,
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a0 =
        rho_mix_rational eps
          (likelihood_pi_over_mu0 sig_pi sig_mu0 (a0 - m_pi) (a0 - m_mu0)) /\
      (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a0 /\
       rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a0 <= C)).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 Heps Hlt Hsp Hsm Q a.
  cbn zeta.
  set (C := 1 / (1 - eps)).
  assert (HCpos : 0 < C).
  { unfold C. unfold Rdiv. apply Rmult_lt_0_compat.
    - lra.
    - apply Rinv_0_lt_compat. lra. }
  assert (H43all : forall x : R,
    (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 x =
      rho_mix_rational eps
        (likelihood_pi_over_mu0 sig_pi sig_mu0 (x - m_pi) (x - m_mu0))) /\
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 x /\
     rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 x <= 1 / (1 - eps)) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 x *
       rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 x =
     gauss_pdf m_pi sig_pi x /\
     mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 x *
       (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 x) ^ 2 <=
     (1 / (1 - eps)) * gauss_pdf m_pi sig_pi x)).
  { intro x.
    pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                  eps m_pi m_mu0 sig_pi sig_mu0 x Heps Hlt Hsp Hsm) as H.
    cbn zeta in H.
    exact H. }
  repeat match goal with |- _ /\ _ => split end.
  - assert (Hdiff : 0 <= sumN Q (fun i : nat =>
        C * gauss_pdf m_pi sig_pi (a i) -
        mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 (a i) *
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)) ^ 2)).
    { apply sumN_nonneg_base.
      intros i Hi.
      destruct (H43all (a i)) as [_ [_ [_ [Hdens Hineq]]]].
      unfold C. lra. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_l in Hdiff.
    lra.
  - destruct (H43all 0) as [_ [_ [Hcanon _]]].
    exact Hcanon.
  - intros B.
    induction B as [|n IH].
    + intros a2. simpl step09_prod. cbn beta. simpl step09_pow. lra.
    + intros a2. simpl step09_prod. cbn beta. simpl step09_pow.
      set (rho_n := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a2 n)).
      assert (Hrn_bd_full : 0 < rho_n /\ rho_n <= 1 / (1 - eps)).
      { destruct (H43all (a2 n)) as [_ [Hbd _]]. unfold rho_n. exact Hbd. }
      destruct Hrn_bd_full as [Hrn_pos Hrn_le0].
      assert (Hrn_le : rho_n <= C) by (unfold C; exact Hrn_le0).
      assert (Hrn_sq : rho_n ^ 2 <= C ^ 2) by nra.
      assert (Hnonneg_all : forall m : nat,
          0 <= step09_prod m (fun i : nat =>
            (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a2 i)) ^ 2)).
      { intro m. induction m as [|k IHk].
        - simpl step09_prod. cbn beta. lra.
        - simpl step09_prod. cbn beta. apply Rmult_le_pos; [exact IHk | nra]. }
      assert (Hnonneg := Hnonneg_all n).
      assert (Hmul : step09_prod n (fun i : nat =>
          (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a2 i)) ^ 2) * rho_n ^ 2
          <= step09_pow (C * C) n * C ^ 2).
      { apply Rmult_le_compat; [exact Hnonneg | nra | exact (IH a2) | exact Hrn_sq]. }
      eapply Rle_trans.
      { exact Hmul. }
      replace (step09_pow (C * C) n * C ^ 2)
        with ((C * C) * step09_pow (C * C) n) by ring.
      lra.
  - intros a0.
    destruct (H43all a0) as [Heq [Hbd _]].
    split.
    + exact Heq.
    + unfold C. exact Hbd.
Qed.
