From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0030_ngq_step11_cramer_quenched_and_gram_isometry
  (Q S N : nat) (F_vec cw_norm_vec : Vec)
  (F_star c_star inv_N : R)
  (Phi Psi M1 M2 : Mat) :
  (2 <= Q)%nat ->
  let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
  let Z_norm := sumN Q omega_raw in
  let w_R_q := fun q => omega_raw q / Z_norm in
  let P1 := span_cov_rect_base S N inv_N Phi Psi M1 in
  let P2 := span_cov_rect_base S N inv_N Phi Psi M2 in
  let K_L := gram_from_Phi N inv_N Phi in
  let K_R := gram_from_Phi N inv_N Psi in
  (sumN Q w_R_q = 1) /\
  (frob_inner N P1 P2 =
    sumN S (fun s1 => sumN S (fun s2 => sumN S (fun t1 => sumN S (fun t2 =>
      K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))).
Proof.
  intros Hq.
  cbn zeta.
  pose proof
    (eq48_quenched_quantile_damping_bessel_and_rect_gram
       Q S N F_vec cw_norm_vec F_star c_star inv_N Phi Psi M1 M2 Hq) as H48.
  cbn zeta in H48.
  destruct H48 as [Hpos [Hnorm [Hvar Hiso]]].
  split.
  - exact (proj2 Hnorm).
  - exact Hiso.
Qed.
