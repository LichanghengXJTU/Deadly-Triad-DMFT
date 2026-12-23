From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step09_rho (sig_mu sig_pi tau xi : R) : R :=
  (sig_mu / sig_pi) *
    exp (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2).

Definition Step09_rho_ub (sig_mu sig_pi Btau : R) : R :=
  (sig_mu / sig_pi) *
    exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).

Lemma Step09_rho_le :
  forall (sig_mu sig_pi Btau tau xi : R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    Rabs tau <= Btau ->
    Step09_rho sig_mu sig_pi tau xi <= Step09_rho_ub sig_mu sig_pi Btau.
Proof.
  intros sig_mu sig_pi Btau tau xi Hspi Hlt HB Htau.
  unfold Step09_rho, Step09_rho_ub.
  set (D := sig_mu ^ 2 - sig_pi ^ 2).
  assert (HD : 0 < D) by (unfold D; nra).
  assert (Hsq : tau ^ 2 <= Btau ^ 2) by
    (unfold Rabs in Htau; destruct (Rcase_abs tau); nra).
  assert (Hcomp :
    - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
    - ((D / (2 * sig_pi ^ 2)) *
         (xi + (sig_mu / D) * tau) ^ 2)
      + tau ^ 2 / (2 * D)).
  { unfold D.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra). }
  rewrite Hcomp.
  set (u := xi + (sig_mu / D) * tau).
  assert (Hu2 : 0 <= u ^ 2) by nra.
  assert (Hkpos : 0 < D / (2 * sig_pi ^ 2)) by
    (unfold Rdiv; apply Rmult_lt_0_compat;
      [exact HD | apply Rinv_0_lt_compat; nra]).
  assert (Hku : 0 <= (D / (2 * sig_pi ^ 2)) * u ^ 2) by
    (apply Rmult_le_pos; [left; exact Hkpos | exact Hu2]).
  assert (Hneg : - ((D / (2 * sig_pi ^ 2)) * u ^ 2) <= 0) by lra.
  assert (Hdiv : tau ^ 2 / (2 * D) <= Btau ^ 2 / (2 * D)).
  { unfold Rdiv.
    apply Rmult_le_compat_r.
    - left. apply Rinv_0_lt_compat. lra.
    - exact Hsq. }
  assert (HEle :
    - ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D) <=
    Btau ^ 2 / (2 * D)) by lra.
  assert (Hexp :
    exp (- ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D)) <=
    exp (Btau ^ 2 / (2 * D))).
  { destruct (Rlt_le_dec
        (- ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D))
        (Btau ^ 2 / (2 * D))) as [HltE | HnltE].
    - left. apply exp_increasing. exact HltE.
    - assert (Heq :
          - ((D / (2 * sig_pi ^ 2)) * u ^ 2) + tau ^ 2 / (2 * D) =
          Btau ^ 2 / (2 * D)) by lra.
      rewrite Heq. right. reflexivity. }
  apply Rmult_le_compat_l.
  - left. unfold Rdiv.
    apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra].
  - exact Hexp.
Qed.

Theorem v0263_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq tau_q xi_q : nat -> R)
         (tau xi Btau sig_mu sig_pi : R),
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> Rabs (tau_q q) <= Btau) ->
    (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
       - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
           (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
         + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 =
       - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
         + (25 / 18) * tau ^ 2) /\
    (forall q, (q < Q)%nat ->
       Step09_rho sig_mu sig_pi (tau_q q) (xi_q q) <=
       Step09_rho_ub sig_mu sig_pi Btau) /\
    (sumN Q (fun q =>
        wq q * Step09_rho sig_mu sig_pi (tau_q q) (xi_q q)) <=
       Step09_rho_ub sig_mu sig_pi Btau).
Proof.
  intros Q wq tau_q xi_q tau xi Btau sig_mu sig_pi
         Hw_nonneg Hsum Hspi Hlt HB Hseq.
  repeat match goal with |- _ /\ _ => split end.
  - field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq; nra).
  - field; repeat split; try (apply Rgt_not_eq; lra); try lra.
  - intros q Hq.
    apply Step09_rho_le;
      [exact Hspi | exact Hlt | exact HB | apply Hseq; exact Hq].
  - set (C := Step09_rho_ub sig_mu sig_pi Btau).
    assert (Hdiff :
      0 <= sumN Q (fun q =>
        wq q * C -
        wq q * Step09_rho sig_mu sig_pi (tau_q q) (xi_q q))).
    { apply sumN_nonneg_base.
      intros q Hq.
      pose proof (Hw_nonneg q Hq) as Hwq.
      pose proof (Hseq q Hq) as Htauq.
      assert (Hrho :
        Step09_rho sig_mu sig_pi (tau_q q) (xi_q q) <= C).
      { unfold C.
        apply Step09_rho_le;
          [exact Hspi | exact Hlt | exact HB | exact Htauq]. }
      nra. }
    rewrite sumN_minus in Hdiff.
    rewrite sumN_scale_r in Hdiff.
    rewrite Hsum in Hdiff.
    lra.
Qed.
