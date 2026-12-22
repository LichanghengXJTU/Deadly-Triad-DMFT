From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0098_ngq_step02_dirac_and_kesten_step :
  forall (N : nat) (w phi_s phi_s' : Vec)
         (r_rew gamma rho Ract sigpi2 F eps L i_next Delta : R),
    0 < sigpi2 ->
    0 < eps ->
    eps < 1 ->
    0 < L ->
    0 < sqrt (INR N) ->
    Delta = r_rew +
      (gamma * dot N w phi_s' - dot N w phi_s) / sqrt (INR N) ->
    (sumN N (fun j : nat => w j * (phi_s' j - phi_s j)) =
       dot N w phi_s' - dot N w phi_s) /\
    (rho * Delta =
       rho * r_rew +
       (rho * gamma * dot N w phi_s' - rho * dot N w phi_s) / sqrt (INR N)) /\
    (F * (rho * Delta) =
       F * rho * r_rew +
       (F * rho * gamma * dot N w phi_s' - F * rho * dot N w phi_s) / sqrt (INR N)) /\
    (1 * (rho * Delta * Ract / sigpi2) =
       rho * r_rew * Ract / sigpi2 +
       (rho * gamma * dot N w phi_s' - rho * dot N w phi_s) * Ract /
         (sigpi2 * sqrt (INR N))) /\
    (rho = L / ((1 - eps) * L + eps) ->
       0 < rho /\ rho <= 1 / (1 - eps)) /\
    ((i_next + gamma * rho * F) ^ 2 =
       i_next ^ 2 + 2 * gamma * i_next * rho * F +
       gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros N w phi_s phi_s' r_rew gamma rho Ract sigpi2 F eps L i_next Delta
         Hsig Heps0 Heps1 HL HsN HDelta.
  assert (Hsig_neq : sigpi2 <> 0) by (apply Rgt_not_eq; exact Hsig).
  assert (HsN_neq : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsN).
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - unfold dot.
    transitivity (sumN N (fun j : nat => w j * phi_s' j - w j * phi_s j)).
    + apply sumN_ext.
      intros j Hj.
      ring.
    + rewrite sumN_minus.
      reflexivity.
  - rewrite HDelta.
    field; repeat split; try lra; try assumption.
  - rewrite HDelta.
    field; repeat split; try lra; try assumption.
  - rewrite HDelta.
    field; repeat split; try lra; try assumption.
  - intros Hratio.
    assert (Hone : 0 < 1 - eps) by lra.
    assert (Hprod : 0 < (1 - eps) * L) by
      (apply Rmult_lt_0_compat; assumption).
    assert (HD : 0 < (1 - eps) * L + eps) by lra.
    split.
    + rewrite Hratio.
      apply Rdiv_lt_0_compat; [exact HL | exact HD].
    + rewrite Hratio.
      apply (Rmult_le_reg_r ((1 - eps) * L + eps)); [exact HD | ].
      replace ((L / ((1 - eps) * L + eps)) * ((1 - eps) * L + eps))
        with L by (field; apply Rgt_not_eq; exact HD).
      replace ((1 / (1 - eps)) * ((1 - eps) * L + eps))
        with (L + eps / (1 - eps))
        by (field; apply Rgt_not_eq; exact Hone).
      assert (Hfrac : 0 < eps / (1 - eps)) by
        (apply Rdiv_lt_0_compat; [exact Heps0 | exact Hone]).
      lra.
  - pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                  i_next gamma rho F 0 0 0 0 0 0 0) as Heq39.
    simpl in Heq39.
    destruct Heq39 as [HKesten _].
    exact HKesten.
Qed.
