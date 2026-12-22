From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0057_ngq_step09_compact_measure_pole_elimination :
  forall (Q : nat) (wq : nat -> R)
         (sig_pi sig_mu tau xi B_tau : R),
    0 < sig_pi ->
    sig_mu ^ 2 - sig_pi ^ 2 > 0 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    Rabs tau <= B_tau ->
    0 <= B_tau ->
    ( (- ((tau + sig_mu * xi) ^ 2)) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
      = - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
            * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) )
    /\
    ( xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
      = - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
        + (25 / 18) * tau ^ 2 )
    /\
    ( sumN Q (fun q : nat => wq q * (xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2))
      <= (25 / 18) * B_tau ^ 2 ).
Proof.
  intros Q wq sig_pi sig_mu tau xi B_tau Hsp Hdelta Hwq Hsum Habs HB.
  assert (Hsp_nz : sig_pi <> 0) by lra.
  assert (Hsp2_gt : 0 < sig_pi ^ 2) by nra.
  assert (Hsp2_nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsp2_gt).
  assert (Hsp2b_gt : 0 < 2 * sig_pi ^ 2) by nra.
  assert (Hsp2b_nz : 2 * sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsp2b_gt).
  assert (Hdel_nz : sig_mu ^ 2 - sig_pi ^ 2 <> 0) by lra.
  assert (Hdel2_gt : 0 < 2 * (sig_mu ^ 2 - sig_pi ^ 2)) by nra.
  assert (Hdel2_nz : 2 * (sig_mu ^ 2 - sig_pi ^ 2) <> 0) by (apply Rgt_not_eq; exact Hdel2_gt).

  assert (Hgen :
    (- ((tau + sig_mu * xi) ^ 2)) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
    = - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
          * (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
      + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))).
  { field; repeat split; try assumption; try lra; try nra. }
  assert (Hcan :
    xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2
    = - (9 / 32) * (xi + (25 / 9) * tau) ^ 2
      + (25 / 18) * tau ^ 2).
  { field; repeat split; lra. }
  assert (HtauSq : tau ^ 2 <= B_tau ^ 2).
  { unfold Rabs in Habs; destruct (Rcase_abs tau); nra. }

  repeat match goal with |- _ /\ _ => split end.
  - exact Hgen.
  - exact Hcan.
  - assert (Hpoint_tau :
        xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 <= (25 / 18) * tau ^ 2).
    { rewrite Hcan.
      set (u := xi + (25 / 9) * tau).
      assert (Hu : 0 <= u ^ 2) by apply pow2_ge_0.
      set (usq := u ^ 2) in *.
      set (tausq := tau ^ 2) in *.
      assert (Hcoef : 0 <= (9 / 32) * usq)
        by (apply Rmult_le_pos; [lra | exact Hu]).
      lra. }
    assert (HtauC : (25 / 18) * tau ^ 2 <= (25 / 18) * B_tau ^ 2).
    { apply Rmult_le_compat_l; [lra | exact HtauSq]. }
    assert (Hpoint_B :
        xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2 <= (25 / 18) * B_tau ^ 2).
    { exact (Rle_trans _ _ _ Hpoint_tau HtauC). }
    set (E := xi ^ 2 / 2 - (25 / 32) * (xi + tau) ^ 2) in *.
    set (C := (25 / 18) * B_tau ^ 2) in *.
    assert (Hdiff :
        0 <= sumN Q (fun q : nat => wq q * C - wq q * E)).
    { apply sumN_nonneg_base.
      intros q Hq.
      assert (Hwq_q : 0 <= wq q) by (apply Hwq; exact Hq).
      assert (Hleq : wq q * E <= wq q * C).
      { apply Rmult_le_compat_l; [exact Hwq_q | exact Hpoint_B]. }
      lra. }
    rewrite sumN_minus in Hdiff.
    rewrite (sumN_scale_r Q C wq) in Hdiff.
    rewrite Hsum in Hdiff.
    rewrite Rmult_1_l in Hdiff.
    lra.
Qed.
