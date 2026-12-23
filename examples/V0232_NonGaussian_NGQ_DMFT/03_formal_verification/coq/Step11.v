From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0232_ngq_step11_cramer_quenched_and_gram_isometry :
  forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R)
         (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
    let omega_raw := fun q : nat =>
      quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
    let Z_norm := sumN Q omega_raw in
    let w_R_q := fun q : nat => omega_raw q / Z_norm in
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
    let K_L := gram_from_Phi N inv_N Phi in
    let K_R := gram_from_Phi N inv_N Psi in
    (forall q : nat, 0 < omega_raw q /\ omega_raw q <= 1) /\
    (0 < Z_norm /\ sumN Q w_R_q = 1) /\
    (0 < 1 - sumN Q (fun q : nat => (w_R_q q) ^ 2)) /\
    (frob_inner N P1 P2 =
       sumN S_cnt (fun s1 : nat =>
         sumN S_cnt (fun s2 : nat =>
           sumN S_cnt (fun t1 : nat =>
             sumN S_cnt (fun t2 : nat =>
               K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))).
Proof.
  intros Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N
         Phi Psi M1 M2 HQ.
  exact (eq48_quenched_quantile_damping_bessel_and_rect_gram
           Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N
           Phi Psi M1 M2 HQ).
Qed.
