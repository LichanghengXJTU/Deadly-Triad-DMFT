From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import
  Step01_03_MicroFGF_Dirac_Fourier
  Step04_06_GaussFeature_OP_MacroAction
  Step07_08_Saddle_Causality_HST
  Step09_10_TiltedWick_ClosedEvolution
  Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_proj_entry :
  forall (N Bs : nat) (inv_s : R) (A : Mat) (c w wperp : Vec),
    (forall i, (i < N)%nat ->
       w i = inv_s * sumN Bs (fun j => A j i * c j) + wperp i) ->
    (forall b, (b < Bs)%nat ->
       sumN N (fun i => A b i * wperp i) = 0) ->
    forall b, (b < Bs)%nat ->
      inv_s * sumN N (fun i => A b i * w i) =
      sumN Bs (fun j => gram_from_Phi N (inv_s * inv_s) A b j * c j).
Proof.
  intros N Bs inv_s A c w wperp Hw Horth b Hb.
  assert (Hw_sum : sumN N (fun i => A b i * w i) =
    sumN N (fun i => A b i * (inv_s * sumN Bs (fun j => A j i * c j) + wperp i))).
  { apply sumN_ext; intros i Hi; rewrite (Hw i Hi); reflexivity. }
  rewrite Hw_sum.
  assert (Hdist : sumN N (fun i => A b i * (inv_s * sumN Bs (fun j => A j i * c j) + wperp i)) =
    sumN N (fun i => A b i * (inv_s * sumN Bs (fun j => A j i * c j))) +
    sumN N (fun i => A b i * wperp i)).
  { rewrite <- (sumN_plus N
      (fun i => A b i * (inv_s * sumN Bs (fun j => A j i * c j)))
      (fun i => A b i * wperp i)).
    apply sumN_ext; intros i Hi; apply Rmult_plus_distr_l. }
  rewrite Hdist.
  rewrite (Horth b Hb).
  rewrite Rplus_0_r.
  assert (Hfac : sumN N (fun i => A b i * (inv_s * sumN Bs (fun j => A j i * c j))) =
    inv_s * sumN N (fun i => A b i * sumN Bs (fun j => A j i * c j))).
  { rewrite <- (sumN_scale_l N inv_s
      (fun i => A b i * sumN Bs (fun j => A j i * c j))).
    apply sumN_ext; intros i Hi; ring. }
  rewrite Hfac.
  assert (Hinner_scale : sumN N (fun i => A b i * sumN Bs (fun j => A j i * c j)) =
    sumN N (fun i => sumN Bs (fun j => A b i * (A j i * c j)))).
  { apply sumN_ext; intros i Hi.
    rewrite <- (sumN_scale_l Bs (A b i) (fun j => A j i * c j)).
    reflexivity. }
  rewrite Hinner_scale.
  rewrite (sumN_comm N Bs (fun i j => A b i * (A j i * c j))).
  assert (Hinner_assoc : forall j, (j < Bs)%nat ->
    sumN N (fun i => A b i * (A j i * c j)) =
    sumN N (fun i => (A b i * A j i) * c j)).
  { intros j Hj; apply sumN_ext; intros i Hi; rewrite <- Rmult_assoc; reflexivity. }
  rewrite (sumN_ext Bs
    (fun j => sumN N (fun i => A b i * (A j i * c j)))
    (fun j => sumN N (fun i => (A b i * A j i) * c j))
    Hinner_assoc).
  assert (Hinner_sum : forall j, (j < Bs)%nat ->
    sumN N (fun i => (A b i * A j i) * c j) =
    sumN N (fun i => A b i * A j i) * c j).
  { intros j Hj; apply (sumN_scale_r N (c j) (fun i => A b i * A j i)). }
  rewrite (sumN_ext Bs
    (fun j => sumN N (fun i => (A b i * A j i) * c j))
    (fun j => sumN N (fun i => A b i * A j i) * c j)
    Hinner_sum).
  rewrite <- Rmult_assoc.
  rewrite <- (sumN_scale_l Bs (inv_s * inv_s)
    (fun j => sumN N (fun i => A b i * A j i) * c j)).
  apply sumN_ext; intros j Hj;
    unfold gram_from_Phi; ring.
Qed.

Theorem v0020_ngq_step07_kernel_span_projection :
  forall (N M Bs : nat)
         (inv_sN inv_sM : R)
         (Phi Psi : Mat)
         (cw cpi w theta wperp tperp : Vec),
    (forall i, (i < N)%nat ->
       w i = inv_sN * sumN Bs (fun j => Phi i j * cw j) + wperp i) ->
    (forall j, (j < Bs)%nat ->
       sumN N (fun i => Phi i j * wperp i) = 0) ->
    (forall i, (i < M)%nat ->
       theta i = inv_sM * sumN Bs (fun j => Psi i j * cpi j) + tperp i) ->
    (forall j, (j < Bs)%nat ->
       sumN M (fun i => Psi i j * tperp i) = 0) ->
    (forall b, (b < Bs)%nat ->
       inv_sN * sumN N (fun i => Phi i b * w i) =
       sumN Bs (fun j =>
         gram_from_Phi N (inv_sN * inv_sN) (fun i j => Phi j i) b j * cw j)) /\
    (forall b, (b < Bs)%nat ->
       inv_sM * sumN M (fun i => Psi i b * theta i) =
       sumN Bs (fun j =>
         gram_from_Phi M (inv_sM * inv_sM) (fun i j => Psi j i) b j * cpi j)).
Proof.
  intros N M Bs inv_sN inv_sM Phi Psi cw cpi w theta wperp tperp
         Hw HorthW Htheta HorthPi.
  split.
  - intros b Hb.
    exact (Step07_proj_entry N Bs inv_sN (fun i j => Phi j i) cw w wperp Hw HorthW b Hb).
  - intros b Hb.
    exact (Step07_proj_entry M Bs inv_sM (fun i j => Psi j i) cpi theta tperp Htheta HorthPi b Hb).
Qed.
