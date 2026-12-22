From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0102_ngq_step07_kernel_span_projection :
  forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : nat -> R) (m : nat),
    inv_sN * dot N
      (fun j : nat => inv_sN * sumN S (fun b : nat => c b * Phi b j))
      (fun j : nat => Phi m j)
    = sumN S (fun b : nat => gram_from_Phi N (inv_sN * inv_sN) Phi b m * c b).
Proof.
  intros N S inv_sN Phi c m.
  unfold dot.
  assert (Hinner :
    sumN N
      (fun j : nat =>
        (inv_sN * sumN S (fun b : nat => c b * Phi b j)) * Phi m j)
    = sumN N
      (fun j : nat =>
        inv_sN * (sumN S (fun b : nat => c b * Phi b j) * Phi m j))).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite Hinner.
  assert (Houter :
    sumN N
      (fun j : nat =>
        inv_sN * (sumN S (fun b : nat => c b * Phi b j) * Phi m j))
    = inv_sN *
      sumN N (fun j : nat => sumN S (fun b : nat => c b * Phi b j) * Phi m j)).
  { apply sumN_scale_l. }
  rewrite Houter.
  replace
    (inv_sN *
      (inv_sN * sumN N (fun j : nat => sumN S (fun b : nat => c b * Phi b j) * Phi m j)))
    with
    ((inv_sN * inv_sN) *
      sumN N (fun j : nat => sumN S (fun b : nat => c b * Phi b j) * Phi m j))
    by ring.
  assert (Hx :
    sumN N
      (fun j : nat => sumN S (fun b : nat => c b * Phi b j) * Phi m j)
    = sumN N
      (fun j : nat => sumN S (fun b : nat => (c b * Phi b j) * Phi m j))).
  { apply sumN_ext; intros j Hj.
    rewrite <- (sumN_scale_r S (Phi m j) (fun b : nat => c b * Phi b j)).
    reflexivity. }
  rewrite Hx.
  rewrite (sumN_comm N S (fun j b : nat => (c b * Phi b j) * Phi m j)).
  assert (Hscale :
    sumN S
      (fun b : nat =>
        (inv_sN * inv_sN) *
        sumN N (fun j : nat => (c b * Phi b j) * Phi m j))
    = (inv_sN * inv_sN) *
      sumN S (fun b : nat => sumN N (fun j : nat => (c b * Phi b j) * Phi m j))).
  { apply sumN_scale_l. }
  rewrite <- Hscale.
  apply sumN_ext; intros b Hb.
  unfold gram_from_Phi.
  assert (Hsum :
    sumN N (fun j : nat => (c b * Phi b j) * Phi m j)
    = c b * sumN N (fun j : nat => Phi b j * Phi m j)).
  { assert (Hmid :
      sumN N (fun j : nat => (c b * Phi b j) * Phi m j)
      = sumN N (fun j : nat => c b * (Phi b j * Phi m j))).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Hmid.
    apply sumN_scale_l. }
  rewrite Hsum.
  assert (Hphi_comm :
    sumN N (fun j : nat => Phi b j * Phi m j)
    = sumN N (fun j : nat => Phi m j * Phi b j)).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite Hphi_comm.
  ring.
Qed.
