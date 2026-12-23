From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step03_dot_sub :
  forall (N : nat) (u v w : Vec),
    dot N u (fun j => v j - w j) = dot N u v - dot N u w.
Proof.
  intros N u v w.
  unfold dot.
  rewrite <- sumN_minus.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Definition step03_kinetic_step
    (N : nat) (Xnext Xcur Xhat : Param3) (Tpi Tmu : Vec) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w Xcur j) +
  dot N (p_pi Xhat) (fun j => p_pi Xnext j - Tpi j) +
  dot N (p_mu Xhat) (fun j => p_mu Xnext j - Tmu j).

Definition step03_feature_step
    (N : nat) (Xhat : Param3) (Jw Jpi Jmu : Vec) : R :=
  dot N (p_w Xhat) Jw +
  dot N (p_pi Xhat) Jpi +
  dot N (p_mu Xhat) Jmu.

Definition step03_expanded_step
    (N : nat) (Xnext Xcur Xhat : Param3)
    (Tpi Tmu : Vec) (Jw Jpi Jmu : Vec) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w Xcur j) +
  dot N (p_pi Xhat) (p_pi Xnext) +
  dot N (p_mu Xhat) (p_mu Xnext) -
  dot N (p_pi Xhat) Tpi -
  dot N (p_mu Xhat) Tmu +
  step03_feature_step N Xhat Jw Jpi Jmu.

Theorem v0228_ngq_step03_fourier_trace_split :
  forall (L N : nat)
         (Xnext Xcur Xhat : nat -> Param3)
         (Tpi Tmu : nat -> Vec)
         (Jw Jpi Jmu : nat -> Vec),
    sumN L
      (fun n =>
         step03_expanded_step N
           (Xnext n) (Xcur n) (Xhat n)
           (Tpi n) (Tmu n)
           (Jw n) (Jpi n) (Jmu n)) =
    sumN L
      (fun n =>
         step03_kinetic_step N
           (Xnext n) (Xcur n) (Xhat n)
           (Tpi n) (Tmu n)) +
    sumN L
      (fun n =>
         step03_feature_step N
           (Xhat n)
           (Jw n) (Jpi n) (Jmu n)).
Proof.
  intros L N Xnext Xcur Xhat Tpi Tmu Jw Jpi Jmu.
  assert (Hstep :
    forall n,
      step03_expanded_step N
        (Xnext n) (Xcur n) (Xhat n)
        (Tpi n) (Tmu n)
        (Jw n) (Jpi n) (Jmu n) =
      step03_kinetic_step N
        (Xnext n) (Xcur n) (Xhat n)
        (Tpi n) (Tmu n) +
      step03_feature_step N
        (Xhat n)
        (Jw n) (Jpi n) (Jmu n)).
  { intros n.
    assert (Hpi :
      dot N (p_pi (Xhat n)) (p_pi (Xnext n)) -
      dot N (p_pi (Xhat n)) (Tpi n) =
      dot N (p_pi (Xhat n))
        (fun j => p_pi (Xnext n) j - Tpi n j)).
    { symmetry. apply step03_dot_sub. }
    assert (Hmu :
      dot N (p_mu (Xhat n)) (p_mu (Xnext n)) -
      dot N (p_mu (Xhat n)) (Tmu n) =
      dot N (p_mu (Xhat n))
        (fun j => p_mu (Xnext n) j - Tmu n j)).
    { symmetry. apply step03_dot_sub. }
    unfold step03_expanded_step, step03_kinetic_step, step03_feature_step.
    lra.
  }
  transitivity
    (sumN L
      (fun n =>
         step03_kinetic_step N
           (Xnext n) (Xcur n) (Xhat n)
           (Tpi n) (Tmu n) +
         step03_feature_step N
           (Xhat n)
           (Jw n) (Jpi n) (Jmu n))).
  - apply sumN_ext.
    intros n Hn.
    apply Hstep.
  - apply sumN_plus.
Qed.
