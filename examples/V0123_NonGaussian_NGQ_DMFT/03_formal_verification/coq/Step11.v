From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0123_ngq_step11_cramer_quenched_and_gram_isometry :
  forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R)
         (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
    (sumN Q
       (fun q =>
          quenched_quantile_raw_weight (F_vec q) F_star
            (cw_norm_vec q) c_star /
          sumN Q
            (fun r =>
               quenched_quantile_raw_weight (F_vec r) F_star
                 (cw_norm_vec r) c_star)) = 1) /\
    (0 < 1 -
         sumN Q
           (fun q =>
              (quenched_quantile_raw_weight (F_vec q) F_star
                 (cw_norm_vec q) c_star /
               sumN Q
                 (fun r =>
                    quenched_quantile_raw_weight (F_vec r) F_star
                      (cw_norm_vec r) c_star)) ^ 2)) /\
    (frob_inner N
       (span_cov_rect_base S_cnt N inv_N Phi Psi M1)
       (span_cov_rect_base S_cnt N inv_N Phi Psi M2) =
     sumN S_cnt (fun s1 =>
       sumN S_cnt (fun s2 =>
         sumN S_cnt (fun t1 =>
           sumN S_cnt (fun t2 =>
             gram_from_Phi N inv_N Phi s1 t1 *
             M1 s1 s2 *
             gram_from_Phi N inv_N Psi s2 t2 *
             M2 t1 t2))))).
Proof.
  intros Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N Phi Psi M1 M2 HQ.
  assert (H48 :=
    eq48_quenched_quantile_damping_bessel_and_rect_gram
      Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N
      Phi Psi M1 M2 HQ).
  cbv beta zeta in H48.
  destruct H48 as [_ [[HZ Hsum] [Hvar Hgram]]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact Hsum.
  - exact Hvar.
  - exact Hgram.
Qed.
