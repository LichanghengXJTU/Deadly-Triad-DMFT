From Coq Require Import Reals Lra Psatz.

Open Scope R_scope.

Theorem v0020_ngq_step09_compact_measure_pole_elimination :
  forall (sig_mu sig_pi tau Btau : R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    Rabs tau <= Btau ->
    and
      (forall xi : R,
       ln (sig_mu / sig_pi)
       - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
       + xi ^ 2 / 2
       =
       ln (sig_mu / sig_pi)
       - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)
         * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
       + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
      (and
        (forall xi : R,
         ln (sig_mu / sig_pi)
         - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)
           * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
         + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
         <=
         ln (sig_mu / sig_pi)
         + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
        (and
          (exists xi : R,
           ln (sig_mu / sig_pi)
           - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)
             * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
           + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
           =
           ln (sig_mu / sig_pi)
           + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
          (and
            (forall xi : R,
             ln (sig_mu / sig_pi)
             - (sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)
               * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
             + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))
             <=
             ln (sig_mu / sig_pi)
             + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
            (and
              (forall xi : R,
               ln (sig_mu / sig_pi)
               - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
               + xi ^ 2 / 2
               <=
               ln (sig_mu / sig_pi)
               + Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
              (and
                (forall xi : R,
                 ln (5 / 4)
                 - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
                 + (25 / 18) * tau ^ 2
                 =
                 ln (5 / 4)
                 - (tau + xi) ^ 2 / (2 * (4 / 5) ^ 2)
                 + xi ^ 2 / 2)
                (and
                  (forall xi : R,
                   ln (5 / 4)
                   - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
                   + (25 / 18) * tau ^ 2
                   <=
                   ln (5 / 4) + (25 / 18) * Btau ^ 2)
                  (forall xi : R,
                   (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
                   =
                   - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
                   + (25 / 18) * tau ^ 2))))))).
Proof.
  intros sig_mu sig_pi tau Btau Hpi Hsp Habs.
  assert (HDraw : 0 < sig_mu ^ 2 - sig_pi ^ 2) by nra.
  set (D := sig_mu ^ 2 - sig_pi ^ 2).
  assert (HD : 0 < D) by (unfold D; exact HDraw).
  assert (Hsq : tau ^ 2 <= Btau ^ 2).
  { unfold Rabs in Habs.
    destruct (Rcase_abs tau) as [Hneg | Hnonneg].
    - simpl in Habs. nra.
    - simpl in Habs. nra. }
  assert (Hcomplete : forall xi : R,
      ln (sig_mu / sig_pi)
      - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
      + xi ^ 2 / 2
      =
      ln (sig_mu / sig_pi)
      - D / (2 * sig_pi ^ 2)
        * (xi + (sig_mu / D) * tau) ^ 2
      + tau ^ 2 / (2 * D)).
  { intros xi. unfold D. field; nra. }
  assert (Hcompleted_sup : forall xi : R,
      ln (sig_mu / sig_pi)
      - D / (2 * sig_pi ^ 2)
        * (xi + (sig_mu / D) * tau) ^ 2
      + tau ^ 2 / (2 * D)
      <=
      ln (sig_mu / sig_pi)
      + tau ^ 2 / (2 * D)).
  { intros xi.
    set (u := xi + (sig_mu / D) * tau).
    assert (Hcoef : 0 <= D / (2 * sig_pi ^ 2)) by
      (unfold Rdiv; apply Rmult_le_pos;
       [left; exact HD | left; apply Rinv_0_lt_compat; nra]).
    assert (Hu2 : 0 <= u ^ 2) by nra.
    assert (Hterm : 0 <= (D / (2 * sig_pi ^ 2)) * u ^ 2) by
      (apply Rmult_le_pos; assumption).
    lra. }
  assert (Hsup_attained : exists xi : R,
      ln (sig_mu / sig_pi)
      - D / (2 * sig_pi ^ 2)
        * (xi + (sig_mu / D) * tau) ^ 2
      + tau ^ 2 / (2 * D)
      =
      ln (sig_mu / sig_pi)
      + tau ^ 2 / (2 * D)).
  { exists (-(sig_mu / D) * tau).
    field; nra. }
  assert (Hcompleted_B : forall xi : R,
      ln (sig_mu / sig_pi)
      - D / (2 * sig_pi ^ 2)
        * (xi + (sig_mu / D) * tau) ^ 2
      + tau ^ 2 / (2 * D)
      <=
      ln (sig_mu / sig_pi)
      + Btau ^ 2 / (2 * D)).
  { intros xi.
    assert (Htau_div : tau ^ 2 / (2 * D) <= Btau ^ 2 / (2 * D)) by
      (unfold Rdiv; apply Rmult_le_compat_r;
       [left; apply Rinv_0_lt_compat; nra | exact Hsq]).
    assert (H1 := Hcompleted_sup xi).
    lra. }
  assert (Horig_B : forall xi : R,
      ln (sig_mu / sig_pi)
      - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
      + xi ^ 2 / 2
      <=
      ln (sig_mu / sig_pi)
      + Btau ^ 2 / (2 * D)).
  { intros xi. rewrite (Hcomplete xi). exact (Hcompleted_B xi). }
  assert (Hcanonical_eq : forall xi : R,
      ln (5 / 4)
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
      + (25 / 18) * tau ^ 2
      =
      ln (5 / 4)
      - (tau + xi) ^ 2 / (2 * (4 / 5) ^ 2)
      + xi ^ 2 / 2).
  { intros xi. field; nra. }
  assert (Hcanonical_bound : forall xi : R,
      ln (5 / 4)
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
      + (25 / 18) * tau ^ 2
      <=
      ln (5 / 4) + (25 / 18) * Btau ^ 2).
  { intros xi.
    set (v := xi + (25 / 9) * tau).
    assert (Hv2 : 0 <= v ^ 2) by nra.
    assert (Hcpos : 0 <= (9 / 32) * v ^ 2) by
      (apply Rmult_le_pos; [nra | exact Hv2]).
    assert (Htau25 : (25 / 18) * tau ^ 2 <= (25 / 18) * Btau ^ 2) by
      (apply Rmult_le_compat_l; [nra | exact Hsq]).
    lra. }
  assert (Hcanonical_alg : forall xi : R,
      (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
      =
      - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
      + (25 / 18) * tau ^ 2).
  { intros xi. field; nra. }
  split.
  { exact Hcomplete. }
  split.
  { exact Hcompleted_sup. }
  split.
  { exact Hsup_attained. }
  split.
  { exact Hcompleted_B. }
  split.
  { exact Horig_B. }
  split.
  { exact Hcanonical_eq. }
  split.
  { exact Hcanonical_bound. }
  { exact Hcanonical_alg. }
Qed.
