From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_Kphi (N : nat) (inv_sN : R) (Phi : Mat) : Mat :=
  fun i j => inv_sN * inv_sN * sumN N (fun a => Phi i a * Phi j a).

Definition step07_Kpsi (M : nat) (inv_sM : R) (Psi : Mat) : Mat :=
  step07_Kphi M inv_sM Psi.

Definition step07_w_c (N : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) : Vec :=
  fun j => inv_sN * sumN N (fun a => Phi a j * cw a).

Definition step07_Vw (N : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun i => inv_sN * dot N (fun j => Phi i j) w.

Lemma step07_kernel_span :
  forall (N : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) (i : nat),
    step07_Vw N inv_sN Phi (step07_w_c N inv_sN Phi cw) i =
    sumN N (fun j => step07_Kphi N inv_sN Phi i j * cw j).
Proof.
  intros N inv_sN Phi cw i.
  unfold step07_Vw, dot, step07_w_c, step07_Kphi.
  transitivity
    (inv_sN * inv_sN *
       sumN N (fun j => sumN N (fun a => Phi i a * Phi j a * cw j))).
  - assert
      (HL1 :
        inv_sN *
        sumN N (fun j => Phi i j *
          (inv_sN * sumN N (fun a => Phi a j * cw a))) =
        inv_sN * inv_sN *
        sumN N (fun j =>
          sumN N (fun a => Phi i j * (Phi a j * cw a)))).
    { replace
        (sumN N (fun j => Phi i j *
          (inv_sN * sumN N (fun a => Phi a j * cw a))))
        with
        (inv_sN *
          sumN N (fun j => Phi i j *
            sumN N (fun a => Phi a j * cw a))).
      { assert
          (Hinside :
            sumN N (fun j => Phi i j *
              sumN N (fun a => Phi a j * cw a)) =
            sumN N (fun j =>
              sumN N (fun a => Phi i j * (Phi a j * cw a)))).
        { apply sumN_ext; intros j Hj.
          rewrite <- (sumN_scale_l N (Phi i j)
                        (fun a => Phi a j * cw a)).
          apply sumN_ext; intros a Ha; ring. }
        rewrite Hinside. ring. }
      { rewrite <- sumN_scale_l.
        apply sumN_ext; intros j Hj; ring. } }
    rewrite HL1.
    assert
      (Hcomm :
        sumN N (fun j => sumN N (fun a => Phi i j * (Phi a j * cw a))) =
        sumN N (fun j => sumN N (fun a => Phi i a * Phi j a * cw j))).
    { rewrite (sumN_comm N N
                 (fun x y : nat => Phi i x * (Phi y x * cw y))).
      apply sumN_ext; intros j Hj.
      apply sumN_ext; intros a Ha; ring. }
    rewrite Hcomm. reflexivity.
  - symmetry.
    assert
      (HR1 :
        sumN N (fun j =>
          (inv_sN * inv_sN * sumN N (fun a => Phi i a * Phi j a)) * cw j) =
        sumN N (fun j =>
          inv_sN * inv_sN *
          (sumN N (fun a => Phi i a * Phi j a) * cw j))).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite HR1.
    rewrite sumN_scale_l.
    assert
      (Hinside2 :
        sumN N (fun j => sumN N (fun a => Phi i a * Phi j a) * cw j) =
        sumN N (fun j => sumN N (fun a => Phi i a * Phi j a * cw j))).
    { apply sumN_ext; intros j Hj.
      rewrite <- (sumN_scale_r N (cw j)
                    (fun a => Phi i a * Phi j a)).
      apply sumN_ext; intros a Ha; ring. }
    rewrite Hinside2. reflexivity.
Qed.

Lemma step07_half_nonzero : forall x : R, x <> 0 -> x / 2 <> 0.
Proof.
  intros x Hx Hdiv.
  unfold Rdiv in Hdiv.
  destruct (Rmult_integral x (/ 2) Hdiv) as [Hx0 | Hinv0].
  - exact (Hx Hx0).
  - assert (H2 : 2 <> 0) by lra.
    assert (Hinv_ne : / 2 <> 0) by (apply Rinv_neq_0_compat; exact H2).
    exact (Hinv_ne Hinv0).
Qed.

Theorem v0019_step07_causal_saddle_reduction :
  forall (N M : nat)
         (B_r inv_sN inv_sM gamma kw kpi kmu yD ytau Fw Fpi Fmu : R)
         (Phi Psi : Mat)
         (cw cpi cmu : Vec)
         (h r F2 H U Q dLH dLU dLQ LH LU LQ : R),
    B_r <> 0 ->
    ((B_r / 2) * (H - h) * dLH + B_r * (U - r) * dLU + (B_r / 2) * (Q - F2) * dLQ =
     (B_r / 2) * dLH * (H - h) + B_r * dLU * (U - r) + (B_r / 2) * dLQ * (Q - F2)) /\
    ((B_r / 2) * (H - h) = 0 -> H = h) /\
    (B_r * (U - r) = 0 -> U = r) /\
    ((B_r / 2) * (Q - F2) = 0 -> Q = F2) /\
    (H + Q = 0 -> U = 0 -> LH = 0 -> LQ = 0 ->
       - (H + U + Q) / 2 + LH * H + LU * U + LQ * Q = 0) /\
    (forall i : nat, (i < N)%nat ->
       step07_Vw N inv_sN Phi (step07_w_c N inv_sN Phi cw) i =
       sumN N (fun j => step07_Kphi N inv_sN Phi i j * cw j)) /\
    (forall i : nat, (i < M)%nat ->
       step07_Vw M inv_sM Psi (step07_w_c M inv_sM Psi cpi) i =
       sumN M (fun j => step07_Kpsi M inv_sM Psi i j * cpi j)) /\
    (forall i : nat, (i < M)%nat ->
       step07_Vw M inv_sM Psi (step07_w_c M inv_sM Psi cmu) i =
       sumN M (fun j => step07_Kpsi M inv_sM Psi i j * cmu j)).
Proof.
  intros N M B_r inv_sN inv_sM gamma kw kpi kmu yD ytau Fw Fpi Fmu
         Phi Psi cw cpi cmu h r F2 H U Q dLH dLU dLQ LH LU LQ HBr.
  repeat split.
  - field; repeat split; try lra; try nra.
  - intros HH.
    destruct (Rmult_integral (B_r / 2) (H - h) HH) as [H0 | Hdiff].
    + exfalso. exact (step07_half_nonzero B_r HBr H0).
    + lra.
  - intros HUeq.
    destruct (Rmult_integral B_r (U - r) HUeq) as [H0 | Hdiff].
    + exfalso. exact (HBr H0).
    + lra.
  - intros HQeq.
    destruct (Rmult_integral (B_r / 2) (Q - F2) HQeq) as [H0 | Hdiff].
    + exfalso. exact (step07_half_nonzero B_r HBr H0).
    + lra.
  - intros Hsum HU0 HLH0 HLQ0.
    rewrite HU0, HLH0, HLQ0.
    replace (H + 0 + Q) with 0 by lra.
    field; repeat split; try lra.
  - intros i Hi. apply step07_kernel_span.
  - intros i Hi. unfold step07_Kpsi. apply step07_kernel_span.
  - intros i Hi. unfold step07_Kpsi. apply step07_kernel_span.
Qed.
