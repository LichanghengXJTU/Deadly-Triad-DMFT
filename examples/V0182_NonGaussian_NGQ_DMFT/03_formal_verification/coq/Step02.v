From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dirac_eval (x0 : R) (f : R -> R) : R := f x0.
Definition step02_dirac_alias := @dirac_eval.

Theorem v0182_ngq_step02_dirac_and_kesten_step :
  forall (N : nat) (kvec phi : Vec)
         (rho Delta Ract sigpi k0 Fcur i_next gamma : R),
    step02_dirac_eval (rho * Delta) (fun x : R => k0 * x)
      = k0 * rho * Delta
    /\
    dot N kvec (fun j => (rho * Delta * Ract / (sigpi * sigpi)) * phi j)
      = (rho * Delta * Ract / (sigpi * sigpi)) * dot N kvec phi
    /\
    ((i_next + gamma * rho * Fcur) ^ 2
      = i_next ^ 2 + 2 * gamma * i_next * rho * Fcur
          + gamma ^ 2 * rho ^ 2 * Fcur ^ 2).
Proof.
  intros.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold step02_dirac_eval. ring.
  - unfold dot.
    transitivity
      (sumN N (fun j => (rho * Delta * Ract / (sigpi * sigpi)) * (kvec j * phi j))).
    + apply sumN_ext; intros j Hj; unfold Rdiv; ring.
    + rewrite sumN_scale_l. reflexivity.
  - pose proof
      (eq39_kesten_emphatic_trace_step_and_supercritical_l2
         i_next gamma rho Fcur 0 0 0 0 0 0 0) as H39.
    cbv zeta in H39.
    destruct H39 as [Hsq _].
    exact Hsq.
Qed.
