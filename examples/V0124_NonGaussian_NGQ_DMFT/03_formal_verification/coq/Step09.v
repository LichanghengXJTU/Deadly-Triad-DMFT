From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Fixpoint Step09_prod (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 1
  | S k => f k * Step09_prod k f
  end.

Lemma Step09_sumN_nonneg : forall (Q : nat) (f : nat -> R),
  (forall q, (q < Q)%nat -> 0 <= f q) -> 0 <= sumN Q f.
Proof.
  intros Q f H.
  induction Q as [| Q IH].
  - simpl; lra.
  - simpl.
    assert (Hq : 0 <= f Q) by (apply H; lia).
    assert (IH' : 0 <= sumN Q f) by (apply IH; intros q Hq_lt; apply H; lia).
    nra.
Qed.

Lemma Step09_pow_nonneg : forall (c : R) (n : nat), 0 <= c -> 0 <= c ^ n.
Proof.
  intros c n Hc.
  induction n as [| n IH].
  - simpl; lra.
  - simpl; apply Rmult_le_pos; assumption.
Qed.

Lemma Step09_prod_sq_le_U_pow2B :
  forall (B : nat) (U : R) (f : nat -> R),
    1 <= U ->
    (forall i, (i < B)%nat -> 0 <= f i /\ f i <= U) ->
    0 <= Step09_prod B (fun i => f i ^ 2) /\
    Step09_prod B (fun i => f i ^ 2) <= U ^ (2 * B).
Proof.
  intros B.
  induction B as [| k IH]; intros U f HU Hf.
  - split; simpl; lra.
  - assert (Hfk : 0 <= f k /\ f k <= U).
    { apply Hf. lia. }
    destruct Hfk as [Hfk0 Hfk_le].
    assert (Hf' : forall i, (i < k)%nat -> 0 <= f i /\ f i <= U).
    { intros i Hi. apply Hf. lia. }
    destruct (IH U f HU Hf') as [Hprod0 Hprod_le].
    assert (HU0 : 0 <= U) by lra.
    split.
    + change (0 <= f k ^ 2 * Step09_prod k (fun i => f i ^ 2)).
      apply Rmult_le_pos.
      * replace (f k ^ 2) with (f k * f k) by ring.
        apply Rmult_le_pos; assumption.
      * exact Hprod0.
    + assert (Hfk_sq_le : f k ^ 2 <= U ^ 2).
      { replace (f k ^ 2) with (f k * f k) by ring.
        replace (U ^ 2) with (U * U) by ring.
        nra. }
      assert (Hfksq0 : 0 <= f k ^ 2).
      { replace (f k ^ 2) with (f k * f k) by ring.
        apply Rmult_le_pos; assumption. }
      assert (HUsq0 : 0 <= U ^ 2).
      { replace (U ^ 2) with (U * U) by ring.
        apply Rmult_le_pos; lra. }
      assert (Hexp_nonneg : 0 <= U ^ (2 * k)).
      { apply Step09_pow_nonneg. exact HU0. }
      assert (H1 : f k ^ 2 * Step09_prod k (fun i => f i ^ 2) <=
                  U ^ 2 * Step09_prod k (fun i => f i ^ 2)).
      { apply Rmult_le_compat_r; [exact Hprod0 | exact Hfk_sq_le]. }
      assert (H2 : U ^ 2 * Step09_prod k (fun i => f i ^ 2) <=
                  U ^ 2 * U ^ (2 * k)).
      { apply Rmult_le_compat_l; [exact HUsq0 | exact Hprod_le]. }
      assert (Hterm : f k ^ 2 * Step09_prod k (fun i => f i ^ 2) <=
                      U ^ 2 * U ^ (2 * k)).
      { lra. }
      assert (Hexp : U ^ (2 * S k) = U ^ 2 * U ^ (2 * k)).
      { replace (2 * S k)%nat with (S (S (2 * k)))%nat by lia.
        replace (U ^ 2) with (U * U) by ring.
        simpl.
        ring. }
      change (f k ^ 2 * Step09_prod k (fun i => f i ^ 2) <=
              U ^ (2 * S k)).
      rewrite Hexp.
      exact Hterm.
Qed.

Theorem v0124_ngq_step09_compact_measure_pole_elimination :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (Q B : nat) (wq rho_arr : nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    eps = 1 / 4 ->
    0 < likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q (fun q => wq q * rho_arr q) = 1 ->
    (forall q, (q < Q)%nat -> 0 < rho_arr q /\ rho_arr q <= 1 / (1 - eps)) ->
    (forall i, (i < B)%nat -> 0 < rho_arr i /\ rho_arr i <= 1 / (1 - eps)) ->
    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
      rho_mix_rational eps (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)) /\
    0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
    rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps) /\
    0 < (1 - eps) * likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) + eps /\
    1 / (1 - eps) = 4 / 3 /\
    mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
      gauss_pdf m_pi sig_pi a /\
    mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
      (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) <=
      (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a /\
    sumN Q (fun q => wq q * rho_arr q ^ 2) <= 1 / (1 - eps) /\
    Step09_prod B (fun i => rho_arr i ^ 2) <= (1 / (1 - eps)) ^ (2 * B) /\
    Step09_prod B (fun i => rho_arr i ^ 2) <= (4 / 3) ^ (2 * B).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Q B wq rho_arr
         Heps0 Heps1 Hsigpi Hsigmu Heps14 HL Hwsum Hwnn Hrhomean HrhoQ HrhoB.
  pose proof (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
                eps m_pi m_mu0 sig_pi sig_mu0 a
                Heps0 Heps1 Hsigpi Hsigmu) as H43.
  cbn zeta in H43.
  destruct H43 as [Hrho_eq [[Hrho_pos Hrho_le] [Hfour [Hmu_eq Hmu_sq]]]].
  set (L := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)) in *.
  set (U := 1 / (1 - eps)) in *.
  assert (H1e : 0 < 1 - eps) by lra.
  assert (Hden_pos : 0 < (1 - eps) * L + eps).
  { assert (Hprod : 0 < (1 - eps) * L)
      by (apply Rmult_lt_0_compat; assumption).
    lra. }
  assert (HUfour : U = 4 / 3).
  { unfold U. rewrite Heps14. exact Hfour. }
  assert (HU1 : 1 <= U) by lra.
  assert (Hw_bound : sumN Q (fun q => wq q * rho_arr q ^ 2) <= U).
  { assert (Hdiff : 0 <= sumN Q (fun q => wq q * (U * rho_arr q) - wq q * rho_arr q ^ 2)).
    { apply Step09_sumN_nonneg.
      intros q Hq.
      specialize (Hwnn q Hq).
      destruct (HrhoQ q Hq) as [Hrpos Hrle].
      assert (Hr0 : 0 <= rho_arr q) by lra.
      assert (Hwrho : 0 <= wq q * rho_arr q)
        by (apply Rmult_le_pos; assumption).
      assert (HUminus : 0 <= U - rho_arr q) by lra.
      replace (wq q * (U * rho_arr q) - wq q * rho_arr q ^ 2)
        with ((wq q * rho_arr q) * (U - rho_arr q)) by ring.
      apply Rmult_le_pos; assumption. }
    rewrite sumN_minus in Hdiff.
    assert (HA : sumN Q (fun q => wq q * (U * rho_arr q)) = U).
    { transitivity (sumN Q (fun q => (wq q * rho_arr q) * U)).
      - apply sumN_ext. intros q Hq. ring.
      - rewrite sumN_scale_r, Hrhomean. ring. }
    rewrite HA in Hdiff.
    lra. }
  assert (Hprod_bound : Step09_prod B (fun i => rho_arr i ^ 2) <= U ^ (2 * B)).
  { assert (Hprod_lemma := Step09_prod_sq_le_U_pow2B B U rho_arr HU1).
    assert (Hf : forall i, (i < B)%nat -> 0 <= rho_arr i /\ rho_arr i <= U).
    { intros i Hi. destruct (HrhoB i Hi) as [Hrpos Hrle].
      split; [lra | exact Hrle]. }
    destruct (Hprod_lemma Hf) as [Hp0 Hple].
    exact Hple. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hrho_eq.
  - exact Hrho_pos.
  - exact Hrho_le.
  - exact Hden_pos.
  - exact HUfour.
  - exact Hmu_eq.
  - exact Hmu_sq.
  - exact Hw_bound.
  - exact Hprod_bound.
  - rewrite <- HUfour. exact Hprod_bound.
Qed.
