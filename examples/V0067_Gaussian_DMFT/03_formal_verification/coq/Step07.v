From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_gram (N : nat) (scale : R) (Phi : Mat) : Mat :=
  fun i k => scale * sumN N (fun j => Phi i j * Phi k j).

Definition step07_fapply (N : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun i => inv_sN * sumN N (fun j => Phi i j * w j).

Definition step07_ftrans (N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN N (fun i => Phi i j * c i).

Local Lemma step07_kernel_span_projection_aux :
  forall (N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    step07_fapply N inv_sN Phi (step07_ftrans N inv_sN Phi c) i =
    sumN N (fun k : nat =>
      step07_gram N (inv_sN * inv_sN) Phi i k * c k).
Proof.
  intros N inv_sN Phi c i.
  unfold step07_fapply, step07_ftrans, step07_gram.
  transitivity
    (inv_sN *
       (inv_sN *
          sumN N (fun j : nat =>
            Phi i j * sumN N (fun k : nat => Phi k j * c k)))).
  { assert (H :
        sumN N (fun j : nat =>
          Phi i j * (inv_sN * sumN N (fun k : nat => Phi k j * c k))) =
        sumN N (fun j : nat =>
          inv_sN * (Phi i j * sumN N (fun k : nat => Phi k j * c k)))).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite H.
    rewrite (sumN_scale_l N inv_sN
      (fun j : nat => Phi i j * sumN N (fun k : nat => Phi k j * c k))).
    ring. }
  transitivity
    ((inv_sN * inv_sN) *
       sumN N (fun j : nat =>
         Phi i j * sumN N (fun k : nat => Phi k j * c k))).
  { ring. }
  assert (Hinner :
      sumN N (fun j : nat =>
        Phi i j * sumN N (fun k : nat => Phi k j * c k)) =
      sumN N (fun k : nat =>
        sumN N (fun j : nat => Phi i j * (Phi k j * c k)))).
  { assert (Hstep :
        sumN N (fun j : nat =>
          Phi i j * sumN N (fun k : nat => Phi k j * c k)) =
        sumN N (fun j : nat =>
          sumN N (fun k : nat => Phi i j * (Phi k j * c k)))).
    { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
    rewrite Hstep.
    apply sumN_comm. }
  rewrite Hinner.
  assert (Hk : forall k : nat,
      sumN N (fun j : nat => Phi i j * (Phi k j * c k)) =
      (sumN N (fun j : nat => Phi i j * Phi k j)) * c k).
  { intro k.
    transitivity (sumN N (fun j : nat => (Phi i j * Phi k j) * c k)).
    { apply sumN_ext. intros j Hj. ring. }
    apply sumN_scale_r. }
  rewrite (sumN_ext N
    (fun k : nat => sumN N (fun j : nat => Phi i j * (Phi k j * c k)))
    (fun k : nat => (sumN N (fun j : nat => Phi i j * Phi k j)) * c k)
    (fun k _ => Hk k)).
  transitivity
    (sumN N (fun k : nat =>
      (inv_sN * inv_sN) *
        ((sumN N (fun j : nat => Phi i j * Phi k j)) * c k))).
  { symmetry. apply sumN_scale_l. }
  transitivity
    (sumN N (fun k : nat =>
      ((inv_sN * inv_sN) * sumN N (fun j : nat => Phi i j * Phi k j)) * c k)).
  { apply sumN_ext. intros k Hk'. ring. }
  reflexivity.
Qed.

Local Lemma step07_dot_zero_l :
  forall (N : nat) (u v : Vec),
    (forall i : nat, (i < N)%nat -> u i = 0) -> dot N u v = 0.
Proof.
  intros N u v Hu.
  unfold dot.
  transitivity (sumN N (fun _ : nat => 0)).
  { apply sumN_ext. intros i Hi. rewrite (Hu i Hi). ring. }
  apply sumN_zero.
Qed.

Local Lemma step07_dot_zero_r :
  forall (N : nat) (u v : Vec),
    (forall i : nat, (i < N)%nat -> v i = 0) -> dot N u v = 0.
Proof.
  intros N u v Hv.
  unfold dot.
  transitivity (sumN N (fun _ : nat => 0)).
  { apply sumN_ext. intros i Hi. rewrite (Hv i Hi). ring. }
  apply sumN_zero.
Qed.

Definition step07_inner3 (N : nat) (X Y : Param3) : R :=
  dot N (p_w X) (p_w Y) +
  dot N (p_pi X) (p_pi Y) +
  dot N (p_mu X) (p_mu Y).

Definition step07_S_collective_pair
    (N : nat) (Smacro : R) (O L : Param3) : R :=
  Smacro + step07_inner3 N O L.

Theorem v0067_step07_causal_saddle_reduction :
  forall (N M : nat) (inv_sN inv_sM : R) (Phi Psi : Mat)
         (cw cpi : Vec) (Smacro dSm : R)
         (O L dO dL : Param3),
    Smacro = 0 ->
    (forall i : nat, (i < N)%nat -> p_w L i = 0) ->
    (forall i : nat, (i < N)%nat -> p_pi O i = 0) ->
    (forall i : nat, (i < N)%nat -> p_mu L i = 0) ->
    (dSm + step07_inner3 N dO L = 0) ->
    (step07_inner3 N O dL = 0) ->
    dSm = 0 ->
    (dSm + step07_inner3 N dO L = 0) /\
    (step07_inner3 N O dL = 0) /\
    (((dSm + step07_inner3 N dO L) +
        (- step07_inner3 N dO L - dSm) + dSm) = 0) /\
    (step07_S_collective_pair N Smacro O L = 0) /\
    (forall i : nat,
       step07_fapply N inv_sN Phi (step07_ftrans N inv_sN Phi cw) i =
       sumN N (fun k : nat =>
         step07_gram N (inv_sN * inv_sN) Phi i k * cw k)) /\
    (forall i : nat,
       step07_fapply M inv_sM Psi (step07_ftrans M inv_sM Psi cpi) i =
       sumN M (fun k : nat =>
         step07_gram M (inv_sM * inv_sM) Psi i k * cpi k)).
Proof.
  intros N M inv_sN inv_sM Phi Psi cw cpi Smacro dSm O L dO dL
         HSmacro0 HwZero HpiZeroO HmuZero HpairO HpairL Hcausal.
  repeat split.
  - exact HpairO.
  - exact HpairL.
  - assert (Hsum :
        (dSm + step07_inner3 N dO L) +
        (- step07_inner3 N dO L - dSm) + dSm = dSm) by ring.
    rewrite Hsum. exact Hcausal.
  - unfold step07_S_collective_pair, step07_inner3.
    rewrite HSmacro0.
    rewrite (step07_dot_zero_r N (p_w O) (p_w L) HwZero).
    rewrite (step07_dot_zero_l N (p_pi O) (p_pi L) HpiZeroO).
    rewrite (step07_dot_zero_r N (p_mu O) (p_mu L) HmuZero).
    ring.
  - intros i. apply step07_kernel_span_projection_aux.
  - intros i. apply step07_kernel_span_projection_aux.
Qed.
