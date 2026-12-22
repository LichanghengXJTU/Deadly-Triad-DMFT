From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step02_batch_scaling_general : forall (s a c d : R),
  0 < s -> 0 < d ->
  a / ((s * s) * d) * ((s * s) * c) =
  (s * (a / ((s * s) * d))) * (s * c).
Proof.
  intros s a c d Hs Hd.
  assert (Hs0 : s <> 0) by (apply Rgt_not_eq; exact Hs).
  assert (Hd0 : d <> 0) by (apply Rgt_not_eq; exact Hd).
  assert (Hs2_pos : 0 < s * s) by (apply Rmult_lt_0_compat; [exact Hs | exact Hs]).
  assert (Hs2 : s * s <> 0) by (apply Rgt_not_eq; exact Hs2_pos).
  assert (Hsd_pos : 0 < (s * s) * d).
  { apply Rmult_lt_0_compat; [exact Hs2_pos | exact Hd]. }
  assert (Hsd : (s * s) * d <> 0) by (apply Rgt_not_eq; exact Hsd_pos).
  assert (Hsd2_pos : 0 < s * d) by (apply Rmult_lt_0_compat; [exact Hs | exact Hd]).
  assert (Hsd2 : s * d <> 0) by (apply Rgt_not_eq; exact Hsd2_pos).
  field; repeat split; try assumption; try (apply Rgt_not_eq; nra).
Qed.

Theorem v0054_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (gamma etaw etap etamu sig_pi sig_mu rho Delta R_act kc ka phis : R)
         (phi : nat -> Vec)
         (w w_R : Vec)
         (s s_next : nat)
         (Gfun : nat -> nat -> R)
         (F_mu : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    (forall b : nat, (b < Bbatch)%nat -> F_mu b = 0) ->
    (dirac_eval s (fun y1 => dirac_eval s_next (fun y2 => Gfun y1 y2)) = Gfun s s_next)
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\ ((etaw / (INR Bbatch * sqrt (INR N))) * (INR Bbatch * (kc * rho * Delta * phis)) =
        (sqrt (INR Bbatch) * (etaw / (INR Bbatch * sqrt (INR N)))) *
          (sqrt (INR Bbatch) * (kc * rho * Delta * phis)))
    /\ ((etap / (INR Bbatch * sqrt (INR M))) * (INR Bbatch * (ka * force_pi sig_pi rho Delta R_act)) =
        (sqrt (INR Bbatch) * (etap / (INR Bbatch * sqrt (INR M)))) *
          (sqrt (INR Bbatch) * (ka * force_pi sig_pi rho Delta R_act)))
    /\ ((etamu / (INR Bbatch * sqrt (INR M))) * sumN Bbatch F_mu = 0).
Proof.
  intros N M Bbatch gamma etaw etap etamu sig_pi sig_mu rho Delta R_act kc ka phis phi w w_R s s_next Gfun F_mu HN HM HB Hmu.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat s (fun _ : nat => s_next) Gfun).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (sB := sqrt (INR Bbatch)).
    set (sN := sqrt (INR N)).
    set (Xw := kc * rho * Delta * phis).
    assert (HsB_pos : 0 < sB) by (subst sB; apply sqrt_lt_R0; lra).
    assert (HsN_pos : 0 < sN) by (subst sN; apply sqrt_lt_R0; lra).
    assert (HsB_sq : sB * sB = INR Bbatch) by (subst sB; apply sqrt_sqrt; lra).
    rewrite <- HsB_sq.
    apply (step02_batch_scaling_general sB etaw Xw sN HsB_pos HsN_pos).
  - set (sB := sqrt (INR Bbatch)).
    set (sM := sqrt (INR M)).
    set (Xp := ka * force_pi sig_pi rho Delta R_act).
    assert (HsB_pos : 0 < sB) by (subst sB; apply sqrt_lt_R0; lra).
    assert (HsM_pos : 0 < sM) by (subst sM; apply sqrt_lt_R0; lra).
    assert (HsB_sq : sB * sB = INR Bbatch) by (subst sB; apply sqrt_sqrt; lra).
    rewrite <- HsB_sq.
    apply (step02_batch_scaling_general sB etap Xp sM HsB_pos HsM_pos).
  - assert (Hsum_mu : sumN Bbatch F_mu = 0).
    { transitivity (sumN Bbatch (fun _ : nat => 0)).
      - apply sumN_ext; intros b Hb; apply Hmu; exact Hb.
      - apply sumN_zero. }
    rewrite Hsum_mu.
    apply Rmult_0_r.
Qed.
