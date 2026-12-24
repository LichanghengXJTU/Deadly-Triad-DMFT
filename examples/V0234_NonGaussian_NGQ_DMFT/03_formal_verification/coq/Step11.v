From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* Sampling M, critic trace, actor learned. Quantile and Bessel integration on unchanged paths. The two widths are independent. *)
Theorem v0234_ngq_step11_cramer_quenched_and_gram_isometry :
    (forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : R)
  (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat -> 0 < F_star -> 0 < c_star ->
  let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
  let Z_norm    := sumN Q omega_raw in
  let w_R_q     := fun q => omega_raw q / Z_norm in
  let P1        := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
  let P2        := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
  let K_L       := gram_from_Phi N inv_N Phi in
  let K_R       := gram_from_Phi N inv_N Psi in
  (forall q, 0 < omega_raw q /\ omega_raw q <= 1) /\
  (0 < Z_norm /\ sumN Q w_R_q = 1) /\
  (0 < 1 - sumN Q (fun q => (w_R_q q)^2)) /\
  (frob_inner N P1 P2 =
   sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
     sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
       K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) /\
    (forall (population nodes lo xLo xHi : R),
       let level := Rmax (95 / 100) (1 - ln 2 / population) in
       let frac := (nodes - 1) * level - lo in
       0 < population -> 0 <= frac -> frac <= 1 -> xLo <= xHi ->
       (95 / 100 <= level) /\ (level <= 1) /\
       (xLo + frac * (xHi - xLo) = (1 - frac) * xLo + frac * xHi) /\
       (xLo <= xLo + frac * (xHi - xLo)) /\ (xLo + frac * (xHi - xLo) <= xHi)) /\
    (forall (S_cnt : nat) (Kphi : Mat) (cw : Vec),
       let quadratic := sumN S_cnt (fun r => sumN S_cnt (fun s => cw r * Kphi r s * cw s)) in
       let cwNorm := sqrt (Rmax quadratic 0) in
       (cwNorm ^ 2 = Rmax quadratic 0) /\
       (0 <= quadratic -> cwNorm ^ 2 = quadratic)) /\
    (forall (threshold : R), pos_part_R (0 / threshold - 1) = 0) /\
    (forall (x t h eps : R),
       0 < x -> 0 < eps -> 0 < t -> 2*t < x -> 2*t < eps*x ->
       let weight := 1 / (1 + (pos_part_R (x/t - 1))^2 + h^2) in
       (0 < weight) /\ (weight < eps)) /\
    (forall (x t : R), 0 <= t -> 0 <= x -> x <= t -> pos_part_R (x/t - 1) = 0) /\
    (forall (Q : nat) (level : R) (belowF belowC raw_q : Vec),
       let count := sumN Q (fun _ => 1) in
       let Z := sumN Q raw_q in
       4 <= count -> 95/100 <= level ->
       (count-1)*level < sumN Q belowF -> (count-1)*level < sumN Q belowC ->
       (forall q, (q < Q)%nat -> belowF q + belowC q - 1 <= raw_q q) ->
       (forall q, (q < Q)%nat -> 0 <= raw_q q) -> (forall q, (q < Q)%nat -> raw_q q <= 1) ->
       (1 < Z) /\ (0 < 1 - sumN Q (fun q => (raw_q q / Z)^2))) /\
    (forall (Q i : nat) (raw_q : Vec),
       let Z := sumN Q raw_q in
       let w := fun q => raw_q q / Z in
       (forall q, (q < Q)%nat -> 0 <= raw_q q) -> (i < Q)%nat -> 0 < raw_q i -> raw_q i < Z ->
       (0 < Z) /\ (sumN Q w = 1) /\ (0 < 1 - sumN Q (fun q => (w q)^2))) /\
    (forall (Q : nat) (w x y : Vec),
       let xbar := sumN Q (fun q => w q * x q) in
       let ybar := sumN Q (fun q => w q * y q) in
       let denom := 1 - sumN Q (fun q => (w q)^2) in
       let moment := sumN Q (fun q => w q * (x q - xbar) * (y q - ybar)) / denom in
       sumN Q w = 1 -> 0 < denom ->
       (moment * denom = sumN Q (fun q => w q * x q * y q) - xbar * ybar) /\
       (moment = sumN Q (fun q => w q * (y q - ybar) * (x q - xbar)) / denom)) /\
    (forall (Q : nat) (w x : Vec) (offset : R), sumN Q w = 1 ->
       sumN Q (fun q => w q * (offset + x q)) = offset + sumN Q (fun q => w q * x q)) /\
    (forall (Q D : nat) (w a : Vec) (z : Mat),
       sumN Q (fun q => w q * sumN D (fun i => a i * z q i)) =
       sumN D (fun i => a i * sumN Q (fun q => w q * z q i))) /\
    (forall (Q D : nat) (w a b : Vec) (centered : Mat),
       let denom := 1 - sumN Q (fun q => (w q)^2) in
       let covAB := fun i j => sumN Q (fun q => w q * centered q i * centered q j) / denom in
       let dotA := fun q => sumN D (fun i => a i * centered q i) in
       let dotB := fun q => sumN D (fun j => b j * centered q j) in
       sumN Q (fun q => w q * (dotA q * dotB q)) / denom =
       sumN D (fun i => sumN D (fun j => a i * covAB i j * b j))) /\
    (forall (S_cnt N M : nat) (Phi Psi M1 M2 : Mat),
       let P := fun (C : Mat) i j => sumN S_cnt (fun t => Psi t j * sumN S_cnt (fun s => Phi s i * C s t)) in
       let gramLeft := fun s u => sumN N (fun i => Phi s i * Phi u i) in
       let gramRight := fun t v => sumN M (fun j => Psi t j * Psi v j) in
       sumN N (fun i => sumN M (fun j => P M1 i j * P M2 i j)) =
       sumN S_cnt (fun t => sumN S_cnt (fun v =>
         gramRight t v * sumN S_cnt (fun s => sumN S_cnt (fun u => gramLeft s u * M1 s t * M2 u v))))) /\
    (forall (Q : nat) (w centerX centerY : Vec) (width : R),
       let denom := 1 - sumN Q (fun q => (w q)^2) in
       0 <= width ->
       width * (sumN Q (fun q => w q * centerX q * centerY q) / denom) =
       sumN Q (fun q => w q * (sqrt width * centerX q) * (sqrt width * centerY q)) / denom) /\
    (forall (p m gap residual : R),
       let h := 2*m^2 - p^2 in
       0 < p -> 0 < m -> 0 < h ->
       (-(residual^2)/p^2 + (residual-gap)^2/(2*m^2) =
       -(h/(2*m^2*p^2))*(residual+p^2*gap/h)^2 + gap^2/h)) /\
    (forall (p m gamma : R),
       let h := 2*m^2 - p^2 in
       0 < p -> 0 < m -> 0 < h ->
       (gamma^2*m/p^2) * (m*p/sqrt h) =
       gamma^2*m^2/(p*sqrt h)) /\
    (forall (p m gap logRatio : R),
       let h := 2*m^2 - p^2 in
       let slope := m^2-p^2 in
       let lambda2 := 2*logRatio - ln (h/p^2)/2 + gap^2/h in
       let v2 := logRatio - slope/(2*h) + gap^2*(3*h-2*slope)/(2*h^2) in
       0 < h ->
       2*v2-lambda2 = ln (h/p^2)/2 - slope/h + 2*m^2*gap^2/h^2) /\
    (forall (population rate n B : R), 0 < rate ->
       (n * B <= ln population / rate <-> n * B * rate <= ln population)) /\
    (forall (population rate n B : R), 0 < rate -> 0 < B -> 1 <= n ->
       ln population / rate < B -> ln population / rate < n * B) /\
    (forall (Q : nat) (wOld wNew z zNew : Vec),
       sumN Q (fun q => wNew q * zNew q) - sumN Q (fun q => wOld q * z q) =
       sumN Q (fun q => wOld q * (zNew q - z q)) +
       sumN Q (fun q => (wNew q - wOld q) * zNew q)).
Proof.
  split. {
    intros Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N Phi Psi M1 M2 hQ2 _ _.
    exact (eq48_quenched_quantile_damping_bessel_and_rect_gram Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N Phi Psi M1 M2 hQ2).
  }
  split. {
    intros population nodes lo xLo xHi level frac hp hl hh h.
    assert (Hlog : 0 <= ln 2) by (rewrite <- ln_1; left; apply ln_increasing; lra).
    assert (Hq : 0 <= ln 2 / population) by (unfold Rdiv; apply Rmult_le_pos; [exact Hlog|left;apply Rinv_0_lt_compat;exact hp]).
    repeat split.
    - unfold level; apply Rmax_l.
    - unfold level; apply Rmax_lub; lra.
    - ring.
    - nra.
    - nra.
  }
  split. {
    intros S_cnt Kphi cw quadratic cwNorm.
    assert (hq : cwNorm ^ 2 = Rmax quadratic 0).
    { unfold cwNorm. rewrite pow2_sqrt; [reflexivity|apply Rmax_r]. }
    split; [exact hq|intro h; rewrite hq; apply Rmax_left; exact h].
  }
  split. {
    intros threshold. unfold pos_part_R. apply Rmax_right. unfold Rdiv. lra.
  }
  split. {
    intros x t h eps hx he ht h1 h2 weight.
    assert (hh : pos_part_R (x/t - 1) = x/t - 1).
    { unfold pos_part_R. apply Rmax_left. apply Rmult_le_reg_r with t; [lra|].
      replace ((x/t-1)*t) with (x-t) by (field; lra). lra. }
    assert (hden : 0 < 1 + (pos_part_R (x/t - 1))^2 + h^2) by nra.
    unfold weight. split.
    - unfold Rdiv. apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra].
    - apply Rmult_lt_reg_r with (1 + (pos_part_R (x/t - 1))^2 + h^2); [exact hden|].
      replace (1 / (1 + (pos_part_R (x/t - 1))^2 + h^2) * (1 + (pos_part_R (x/t - 1))^2 + h^2)) with 1 by (field; lra). rewrite hh.
      assert (h3 : 4*t^2 < eps*x^2) by nra.
      assert (h4 : x^2 <= 4*(x-t)^2) by nra.
      apply Rmult_lt_reg_r with (t^2); [nra|].
      replace (eps * (1 + (x/t - 1)^2 + h^2) * t^2) with (eps * (t^2 + (x-t)^2 + (h*t)^2)) by (field; lra).
      pose proof (Rmult_le_compat_l eps _ _ (Rlt_le _ _ he) h4).
      pose proof (Rmult_le_pos eps (t^2) (Rlt_le _ _ he) ltac:(nra)).
      pose proof (Rmult_le_pos eps ((h*t)^2) (Rlt_le _ _ he) ltac:(nra)).
      lra.
  }
  split. {
    intros x t ht hx h. unfold pos_part_R. apply Rmax_right.
    destruct ht as [hpos|heq].
    - apply Rmult_le_reg_r with t; [lra|]. replace ((x/t-1)*t) with (x-t) by (field; lra). lra.
    - subst t. assert (x=0) by lra. subst x. unfold Rdiv. lra.
  }
  split. {
    intros Q level belowF belowC raw_q count Z hc hl hf hk hb hp hu.
    assert (lower : 0 <= sumN Q (fun q => raw_q q - (belowF q + belowC q - 1))).
    { apply sumN_nonneg_base. intros q hq. pose proof (hb q hq). lra. }
    rewrite sumN_minus, sumN_minus, sumN_plus in lower. fold count Z in lower.
    assert (hz : 1 < Z) by nra.
    assert (upper : 0 <= sumN Q (fun q => raw_q q - (raw_q q)^2)).
    { apply sumN_nonneg_base. intros q hq. pose proof (hp q hq). pose proof (hu q hq). nra. }
    rewrite sumN_minus in upper. fold Z in upper.
    assert (heq : sumN Q (fun q => (raw_q q / Z)^2) = sumN Q (fun q => (raw_q q)^2) / Z^2).
    { unfold Rdiv. rewrite <- sumN_scale_r. apply sumN_ext. intros. field. lra. }
    split; [exact hz|]. rewrite heq.
    apply Rmult_lt_reg_r with (Z^2); [nra|].
    replace ((1 - sumN Q (fun q => raw_q q ^ 2) / Z ^ 2) * Z ^ 2) with
            (Z^2 - sumN Q (fun q => raw_q q ^ 2)) by (field;lra). nra.
  }
  split. {
    intros Q i raw_q Z w hp hi hri hri'.
    assert (hz : 0 < Z) by lra.
    assert (hs : sumN Q w = 1) by (unfold w, Rdiv; rewrite sumN_scale_r; fold Z; field; lra).
    assert (hn : forall q, (q < Q)%nat -> 0 <= w q).
    { intros q hq. unfold w,Rdiv. apply Rmult_le_pos; [apply hp; exact hq|left;apply Rinv_0_lt_compat; exact hz]. }
    assert (hb : forall q, (q < Q)%nat -> 0 <= w q - (w q)^2).
    { intros q hq. pose proof (sumN_elem_le_base Q w q hq hn).
      pose proof (hn q hq). nra. }
    assert (hi0 : 0 < w i) by (unfold w,Rdiv;apply Rmult_lt_0_compat;[exact hri|apply Rinv_0_lt_compat;exact hz]).
    assert (hi1 : w i < 1).
    { unfold w. apply Rmult_lt_reg_r with Z; [exact hz|].
      replace (raw_q i / Z * Z) with (raw_q i) by (field;lra). lra. }
    pose proof (sumN_elem_le_base Q (fun q => w q - (w q)^2) i hi hb) as hf.
    rewrite sumN_minus,hs in hf. repeat split; nra.
  }
  split. {
    intros Q w x y xbar ybar denom moment hs hd.
    unfold moment. split.
    - transitivity (sumN Q (fun q => w q * (x q - xbar) * (y q - ybar))).
      { field. lra. }
      transitivity (sumN Q (fun q => w q * x q * y q) - sumN Q (fun q => ybar * (w q * x q)) - sumN Q (fun q => xbar * (w q * y q)) + sumN Q (fun q => (xbar * ybar) * w q)).
      { rewrite <- sumN_minus, <- sumN_minus, <- sumN_plus.
        apply sumN_ext. intros. ring. }
      rewrite sumN_scale_l, sumN_scale_l, sumN_scale_l, hs. unfold xbar,ybar. ring.
    - unfold Rdiv. f_equal. apply sumN_ext. intros. ring.
  }
  split. {
    intros Q w x offset hs.
    transitivity (offset * sumN Q w + sumN Q (fun q => w q * x q)).
    - rewrite <- sumN_scale_l, <- sumN_plus. apply sumN_ext; intros; ring.
    - rewrite hs. ring.
  }
  split. {
    intros Q D w a z.
    transitivity (sumN Q (fun q => sumN D (fun i => w q * (a i * z q i)))).
    - apply sumN_ext; intros. rewrite sumN_scale_l. reflexivity.
    - rewrite sumN_comm. apply sumN_ext; intros. rewrite <- sumN_scale_l.
      apply sumN_ext; intros; ring.
  }
  split. {
    intros Q D w a b centered denom covAB dotA dotB.
    transitivity (sumN Q (fun q => sumN D (fun i => sumN D (fun j =>
                 w q * (a i * centered q i * (b j * centered q j)) * /denom)))).
    - unfold Rdiv. rewrite <- sumN_scale_r.
      apply sumN_ext; intros q _. unfold dotA, dotB.
      rewrite sumN_mul_prod, <- sumN_scale_l, <- sumN_scale_r.
      apply sumN_ext; intros i _. rewrite sumN_scale_r, <- sumN_scale_l. reflexivity.
    - rewrite sumN_comm. apply sumN_ext. intros i _.
      rewrite sumN_comm. apply sumN_ext. intros j _.
      unfold covAB, Rdiv.
      rewrite <- sumN_scale_r, <- sumN_scale_l, <- sumN_scale_r.
      apply sumN_ext; intros q _; ring.
  }
  split. {
    intros S_cnt N M Phi Psi M1 M2 P gramLeft gramRight.
    assert (proj : forall (D : nat) (A : Mat) (x y : Vec),
        sumN D (fun j => sumN S_cnt (fun t => A t j * x t) * sumN S_cnt (fun v => A v j * y v)) =
        sumN S_cnt (fun t => sumN S_cnt (fun v => sumN D (fun j => A t j * A v j) * x t * y v))).
    { intros D A x y.
      transitivity (sumN D (fun j => sumN S_cnt (fun t => sumN S_cnt (fun v => A t j * x t * (A v j * y v))))).
      - apply sumN_ext. intros j _. rewrite sumN_mul_prod. reflexivity.
      - rewrite sumN_comm. apply sumN_ext. intros t _. rewrite sumN_comm.
        apply sumN_ext. intros v _. rewrite <- sumN_scale_r, <- sumN_scale_r.
        apply sumN_ext. intros j _. ring. }
    transitivity (sumN N (fun i => sumN S_cnt (fun t => sumN S_cnt (fun v => gramRight t v *
                 sumN S_cnt (fun s => Phi s i * M1 s t) * sumN S_cnt (fun u => Phi u i * M2 u v))))).
    - apply sumN_ext. intros i _.
      exact (proj M Psi (fun t => sumN S_cnt (fun s => Phi s i * M1 s t)) (fun v => sumN S_cnt (fun u => Phi u i * M2 u v))).
    - rewrite sumN_comm. apply sumN_ext. intros t _. rewrite sumN_comm.
      apply sumN_ext. intros v _. unfold gramLeft.
      pose proof (proj N Phi (fun s => M1 s t) (fun u => M2 u v)) as hr. cbn beta in hr.
      rewrite <- hr, <- sumN_scale_l. apply sumN_ext. intros i _. ring.
  }
  split. {
    intros Q w centerX centerY width denom hw.
    unfold Rdiv. rewrite <- Rmult_assoc, <- sumN_scale_l. f_equal.
    apply sumN_ext. intros q _.
    transitivity ((sqrt width)^2 * (w q * centerX q * centerY q)).
    - rewrite pow2_sqrt by exact hw. reflexivity.
    - ring.
  }
  split. {
    intros p m gap residual h hp hm hh. unfold h in *. field. lra.
  }
  split. {
    intros p m gamma h hp hm hh. assert (hs : 0 < sqrt h) by (apply sqrt_lt_R0;exact hh).
    field. lra.
  }
  split. {
    intros p m gap logRatio h slope lambda2 v2 hh. unfold v2,lambda2.
    set (lg := ln (h / p^2)). unfold slope, h in *. field. lra.
  }
  split. {
    intros population rate n B hr.
    split; intro h.
    - apply Rmult_le_compat_r with (r := rate) in h; [|lra].
      replace (ln population / rate * rate) with (ln population) in h by (field; lra); exact h.
    - apply Rmult_le_reg_r with rate; [lra|]. replace (ln population / rate * rate) with (ln population) by (field; lra). exact h.
  }
  split. {
    intros; nra.
  }
  intros. rewrite <- sumN_minus, <- sumN_plus. apply sumN_ext. intros. ring.
Qed.
