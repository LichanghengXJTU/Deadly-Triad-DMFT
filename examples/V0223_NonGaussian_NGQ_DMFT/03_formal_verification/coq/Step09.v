From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step09_square (xi tau : R) :
  xi^2/2 - (25/32)*(xi+tau)^2 =
  -(9/32)*(xi+(25/9)*tau)^2 + (25/18)*tau^2.
Proof. field. Qed.

Lemma Step09_action_mass :
  (forall sp sm t r x : R, 0 < sp -> 0 < sm -> 0 < r -> r^2 = 2*sm^2-sp^2 ->
    ((sm/sp)^2) * exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * exp (t^2/r^2)) * ((r/sp) * exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) /\
  (forall sp sm t x : R, 0 < sp -> 0 < sm -> 2*sm^2-sp^2 <= 0 ->
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 /\ 0 <= (sp^2-2*sm^2)/(2*sp^2)).
Proof.
  split.
  - intros sp sm t r x hp hm hr he.
    assert (hx : x^2/2 - (t+sm*x)^2/sp^2 = t^2/r^2 + (-(((r/sp)*(x+2*sm*t/r^2))^2))/2).
    { field_simplify_eq; try lra. replace (r^4) with ((r^2)^2) by ring. rewrite he; ring. }
    assert (hk : (sm/sp)^2 = (sm^2/(sp*r)) * (r/sp)) by (field; lra).
    rewrite hx, exp_plus, hk. ring.
  - intros sp sm t x hp hm h. split.
    + field; lra.
    + unfold Rdiv. apply Rmult_le_pos. nra. left. apply Rinv_0_lt_compat. nra.
Qed.

Theorem v0223_ngq_step09_compact_measure_pole_elimination :
  ((forall sp sm t r x : R, 0 < sp -> 0 < sm -> 0 < r -> r^2 = 2*sm^2-sp^2 ->
    ((sm/sp)^2) * exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * exp (t^2/r^2)) * ((r/sp) * exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) /\
  (forall sp sm t x : R, 0 < sp -> 0 < sm -> 2*sm^2-sp^2 <= 0 ->
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 /\ 0 <= (sp^2-2*sm^2)/(2*sp^2))) /\
  (forall xi tau : R,
    rho_from_densities 0 tau (4/5) 1 (tau+xi) =
      (5/4)*exp (xi^2/2 - (25/32)*(xi+tau)^2)) /\
  (forall xi tau : R,
    xi^2/2 - (25/32)*(xi+tau)^2 =
      -(9/32)*(xi+(25/9)*tau)^2 + (25/18)*tau^2) /\
  (forall (Q : nat) (wq xi tau : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    sumN Q (fun q => wq q * ((5/4)*exp ((xi q)^2/2 - (25/32)*(xi q+tau q)^2))) <=
      (5/4)*exp ((25/18)*Btau^2)) /\
  (forall sp sm tau xi : R, 0 < sp -> 0 < sm -> 0 < sm^2-sp^2 ->
    xi^2/2 - (tau+sm*xi)^2/(2*sp^2) =
      -((sm^2-sp^2)/(2*sp^2))*(xi+sm*tau/(sm^2-sp^2))^2 + tau^2/(2*(sm^2-sp^2))) /\
  (forall sp sm tau xi : R, 0 < sp -> 0 < sm -> 0 < 2*sm^2-sp^2 ->
    2*(xi^2/2 - (tau+sm*xi)^2/(2*sp^2)) - xi^2/2 =
      -((2*sm^2-sp^2)/(2*sp^2))*(xi+2*sm*tau/(2*sm^2-sp^2))^2 + tau^2/(2*sm^2-sp^2)) /\
  (forall sp sm tau xi : R, 0 < sp -> 0 < sm -> 2*sm^2-sp^2 <= 0 ->
    2*(xi^2/2 - (tau+sm*xi)^2/(2*sp^2)) - xi^2/2 =
      (-(2*sm^2-sp^2)/(2*sp^2))*xi^2 - 2*sm*tau*xi/sp^2 - tau^2/sp^2 /\
    0 <= -(2*sm^2-sp^2)/(2*sp^2)).
Proof.
  split. { exact Step09_action_mass. }
  split.
  - intros xi tau.
    pose proof (eq02_v0001_gaussian_importance_ratio 0 tau (4/5) 1 xi ltac:(lra) ltac:(lra)) as H.
    cbv zeta in H. rewrite Rmult_1_l, Rminus_0_r in H.
    rewrite (proj1 H). unfold rho_compact_R.
    f_equal; [field|f_equal; field].
  - split; [exact Step09_square|]. split.
    + intros Q wq xi tau Btau Hsum Hw Htau.
      set (C := (5/4)*exp ((25/18)*Btau^2)).
      assert (H : 0 <= sumN Q (fun q => wq q * C -
          wq q * ((5/4)*exp ((xi q)^2/2 - (25/32)*(xi q+tau q)^2)))).
      { apply sumN_nonneg_base. intros q Hq.
        assert (Hz : forall x y : R, x <= y -> 0 <= y-x) by (intros; lra).
        apply Hz. apply Rmult_le_compat_l; [exact (Hw q Hq)|].
        unfold C. apply Rmult_le_compat_l; [lra|].
        assert (He : forall x y : R, x <= y -> exp x <= exp y).
        { intros x y Hxy. destruct Hxy as [Hxy|Hxy].
          - apply Rlt_le. apply exp_increasing. exact Hxy.
          - rewrite Hxy. apply Rle_refl. }
        apply He. rewrite Step09_square.
        specialize (Htau q Hq).
        assert (Ha : tau q <= Btau) by (pose proof (Rle_abs (tau q)); lra).
        assert (Hb : -tau q <= Btau) by
          (pose proof (Rle_abs (-tau q)) as H1; rewrite Rabs_Ropp in H1; lra).
        assert (Ht : (tau q)^2 <= Btau^2) by nra.
        pose proof (Rle_0_sqr (xi q + (25/9)*tau q)) as Hsq. unfold Rsqr in Hsq. nra. }
      rewrite sumN_minus, sumN_scale_r, Hsum in H. lra.
    + split.
      * intros sp sm tau xi Hsp Hsm Hd. field; split; nra.
      * split.
        -- intros sp sm tau xi Hsp Hsm Hh. field; split; nra.
        -- intros sp sm tau xi Hsp Hsm Hh. split.
           ++ field; nra.
           ++ unfold Rdiv. apply Rmult_le_pos; [lra|].
              apply Rlt_le. apply Rinv_0_lt_compat. nra.
Qed.
